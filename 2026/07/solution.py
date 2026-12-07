#!/usr/bin/env python3

from collections import defaultdict
from collections import namedtuple
from functools import cache

EXPECTED_PART_1 = "10185,13797"


class At(namedtuple("At", "point, x, y")):
    def __str__(self):
        return f"{self.point} is at {self.x},{self.y}"

    def __repr__(self):
        return repr(str(self))


class OffsetFrom(namedtuple("OffsetFrom", "point, ref, dx, dy")):
    def __str__(self):
        return f"{self.point} is {self.dx},{self.dy} from {self.ref}"

    def __repr__(self):
        return repr(str(self))


class Between(namedtuple("Between", "point, p1, p2")):
    def __str__(self):
        return f"{self.point} is between {self.p1} and {self.p2}"

    def __repr__(self):
        return repr(str(self))


def read_input(filename):
    with open(filename) as lines:
        instrs = defaultdict(list)
        for line in lines:
            line = line.strip()
            if "is at" in line:
                point, _, coords = line.partition(" is at ")
                x, y = map(int, coords.split(","))
                instrs[point].append(At(point, x, y))
            elif "is between" in line:
                point, _, refs = line.partition(" is between ")
                p1, p2 = refs.split(" and ")
                instrs[point].append(Between(point, p1, p2))
            elif "from" in line:
                point, _, rest = line.partition(" is ")
                offset, _, ref = rest.partition(" from ")
                dx, dy = map(int, offset.split(","))
                instrs[point].append(OffsetFrom(point, ref, dx, dy))
            else:
                assert False, "unreachable"
        return instrs


def part_1(instructions):
    @cache
    def eval(point):
        for instr in instructions[point]:
            match instr:
                case At(x=x, y=y):
                    return x, y
                case OffsetFrom(ref=ref, dx=dx, dy=dy):
                    x, y = eval(ref)
                    return x + dx, y + dy
                case Between(p1=p1, p2=p2):
                    x, y = eval(p1)
                    X, Y = eval(p2)
                    return (x + X) // 2, (y + Y) // 2
                case _:
                    assert False, "unreachable"

    x, y = eval("SHOVEL")
    return f"{x},{y}"


def test_part_1():
    puzzle_input = read_input("input_test")
    assert part_1(puzzle_input) == EXPECTED_PART_1


def main():
    instructions = read_input("input")
    print(part_1(instructions))


if __name__ == "__main__":
    main()
