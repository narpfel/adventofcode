#!/usr/bin/env python3

import operator
from collections import namedtuple

EXPECTED_PART_1 = 3545

CMP = {"<": operator.lt, ">": operator.gt}
ARITHMETIC = {"+": operator.add, "-": operator.sub}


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


def read_input(filename):
    with open(filename) as lines:
        return [Instr.parse(line) for line in lines]


def part_1(program):
    acc = 2026
    for i, instr in enumerate(program):
        acc = instr.eval(acc)
    return acc


def test_part_1():
    puzzle_input = read_input("input_test")
    assert part_1(puzzle_input) == EXPECTED_PART_1


def main():
    program = read_input("input")
    print(part_1(program))


if __name__ == "__main__":
    main()
