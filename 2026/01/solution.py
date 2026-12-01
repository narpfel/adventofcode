#!/usr/bin/env python3

import math
from collections import Counter

EXPECTED_PART_1 = 186276


def read_input(filename):
    with open(filename) as lines:
        return [int(line) for line in lines]


def part_1(ids):
    return math.prod(id for id, _ in Counter(ids).most_common(3))


def test_part_1():
    puzzle_input = read_input("input_test")
    assert part_1(puzzle_input) == EXPECTED_PART_1


def main():
    ids = read_input("input")
    print(part_1(ids))


if __name__ == "__main__":
    main()
