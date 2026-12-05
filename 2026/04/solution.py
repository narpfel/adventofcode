#!/usr/bin/env python3

from itertools import batched
from itertools import cycle

EXPECTED_PART_1 = 16
EXPECTED_PART_2 = 16


def read_input(filename):
    with open(filename) as lines:
        return [line.strip() for line in lines]


def is_equal(c1, c2):
    return c1 == "?" or c2 == "?" or c1 == c2


def lengthen(s, length):
    return s + ("?",) * (length - len(s))


def find_possible_instrs_len(barcode):
    for chunk_len in range(1, len(barcode) + 1):
        if all(
            all(map(is_equal, barcode, cycle(lengthen(chunk, chunk_len))))
            for chunk in batched(barcode, chunk_len)
        ):
            return chunk_len


def part_1(barcodes):
    return sum(find_possible_instrs_len(barcode) for barcode in barcodes)


def part_2(barcodes):
    return find_possible_instrs_len("".join(barcodes))


def test_part_1():
    puzzle_input = read_input("input_test")
    assert part_1(puzzle_input) == EXPECTED_PART_1


def test_part_2():
    puzzle_input = read_input("input_test_2")
    assert part_2(puzzle_input) == EXPECTED_PART_2


def main():
    barcodes = read_input("input")
    print(part_1(barcodes))
    print(part_2(barcodes))


if __name__ == "__main__":
    main()
