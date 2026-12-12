#!/usr/bin/env pypy3

import operator
import sys
from collections import namedtuple

sys.path.insert(0, "../../2016")
sparse = __import__("20.solution").solution

EXPECTED_PART_1 = 3545
EXPECTED_PART_2 = 40

CMP = {"<": operator.lt, ">": operator.gt, "<=": operator.le, ">=": operator.ge}
INVERTED_CMP = {"<": ">=", ">": "<="}
ARITHMETIC = {"+": operator.add, "-": operator.sub}
INVERTED_ARITHMETIC = {"+": "-", "-": "+"}


class Imm(namedtuple("Imm", "value")):
    @classmethod
    def parse(cls, s):
        try:
            return cls(int(s))
        except ValueError:
            return Acc()

    def eval(self, _acc):
        return self.value


class Acc(namedtuple("Acc", "")):
    def eval(self, acc):
        return acc


class Cond(namedtuple("Cond", "lhs, op, rhs")):
    @classmethod
    def parse(cls, s):
        if not s:
            return Always()
        lhs, op, rhs = s.split()
        assert lhs == "acc"
        return cls(lhs=Acc(), op=op, rhs=Imm(int(rhs)))

    def eval(self, acc):
        return CMP[self.op](self.lhs.eval(acc), self.rhs.eval(acc))

    def invert(self):
        return self._replace(op=INVERTED_CMP[self.op])


class Always(namedtuple("Always", "")):
    def eval(self, _acc):
        return True


class Instr(namedtuple("Instr", "lhs, op, rhs, cond")):
    @classmethod
    def parse(cls, s):
        assert s.startswith("acc = ")
        op, _, cond = s.strip().removeprefix("acc = ").partition(" if ")
        lhs, op, rhs = op.split()
        return cls(lhs=Imm.parse(lhs), op=op, rhs=Imm.parse(rhs), cond=Cond.parse(cond))

    def eval(self, acc):
        if self.cond.eval(acc):
            return ARITHMETIC[self.op](self.lhs.eval(acc), self.rhs.eval(acc))
        else:
            return acc

    def invert(self):
        match self:
            case Instr(op="-", rhs=Acc()):
                return self
            case _:
                return self._replace(op=INVERTED_ARITHMETIC[self.op])


def read_input(filename):
    with open(filename) as lines:
        return [Instr.parse(line) for line in lines]


def part_1(program):
    acc = 2026
    for i, instr in enumerate(program):
        acc = instr.eval(acc)
    return acc


def inverted(program):
    for instr in reversed(program):
        yield instr.invert()


def merge(xs, ys):
    i = 0
    j = 0
    merged = []
    while i in range(len(xs)) and j in range(len(ys)):
        xlo, xhi = xs[i], xs[i + 1]
        ylo, yhi = ys[j], ys[j + 1]
        xrange = range(xlo, xhi + 1)
        yrange = range(ylo, yhi + 1)
        if xhi < ylo:
            # disjoint x < y
            merged.append(xlo)
            merged.append(xhi)
            i += 2
        elif yhi < xlo:
            # disjoint y < x
            merged.append(ylo)
            merged.append(yhi)
            j += 2
        elif xlo in yrange and xhi in yrange:
            # x contained in y
            merged.append(ylo)
            merged.append(yhi)
            i += 2
            j += 2
            assert False, "there are no overlapping ranges for this specific input"
        elif ylo in xrange and yhi in xrange:
            # y contained in x
            merged.append(xlo)
            merged.append(xhi)
            i += 2
            j += 2
            assert False, "there are no overlapping ranges for this specific input"
        elif xhi in yrange:
            # end of x in y
            merged.append(xlo)
            merged.append(yhi)
            i += 2
            j += 2
            assert False, "there are no overlapping ranges for this specific input"
        elif xlo in yrange:
            # start of x in y
            assert yhi in range(xlo, xhi + 1), "equivalently: end of y in x"
            merged.append(ylo)
            merged.append(xhi)
            i += 2
            j += 2
            assert False, "there are no overlapping ranges for this specific input"
        else:
            print(xlo, xhi)
            print(ylo, yhi)
            assert False, "unreachable"

    for i in range(i, len(xs)):
        merged.append(xs[i])

    for j in range(j, len(ys)):
        merged.append(ys[j])

    return merged


def minmax(x, y):
    return min(x, y), max(x, y)


def part_2(program):
    ranges = []
    sparse.insert(ranges, (2026, 2026))

    for instr in inverted(program):
        match instr.cond:
            case Always():
                ranges = sorted([instr.eval(value) for value in ranges])
            case Cond(lhs=Acc(), op=op, rhs=Imm(value=rhs)) as cond:
                instr = instr._replace(cond=Always())
                inverted_cond = cond.invert()
                transformed = []
                originals = []

                ranges = iter(ranges)
                for lo, hi in zip(ranges, ranges, strict=True):
                    transformed_lo, transformed_hi = minmax(instr.eval(lo), instr.eval(hi))

                    if rhs in range(transformed_lo, transformed_hi + 1):
                        if op == "<":
                            transformed_hi = max(transformed_lo, rhs - 1)
                        else:
                            transformed_lo = min(transformed_hi, rhs + 1)
                    if rhs in range(lo, hi + 1):
                        if op == "<":
                            lo = rhs
                        else:
                            hi = rhs

                    if cond.eval(transformed_lo):
                        transformed.append(transformed_lo)
                        transformed.append(transformed_hi)
                    if inverted_cond.eval(lo):
                        originals.append(lo)
                        originals.append(hi)

                transformed.sort()
                originals.sort()
                ranges = list(sparse.compactify(merge(transformed, originals)))
            case _:
                assert False, "unreachable"

    return sparse.length(ranges)


def test_part_1():
    puzzle_input = read_input("input_test")
    assert part_1(puzzle_input) == EXPECTED_PART_1


def test_part_2():
    puzzle_input = read_input("input_test")
    assert part_2(puzzle_input) == EXPECTED_PART_2


def main():
    program = read_input("input")
    print(part_1(program))
    print(part_2(program))


if __name__ == "__main__":
    main()
