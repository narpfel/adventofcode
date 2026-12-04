#!/usr/bin/env pypy3

from heapq import heappop
from heapq import heappush
from itertools import batched
from itertools import chain
from itertools import cycle

EXPECTED_PART_1 = 16
EXPECTED_PART_2 = 16

COLOURS = "roygbv"


def read_input(filename):
    with open(filename) as lines:
        return [line.strip() for line in lines]


def is_equal(c1, c2):
    return c1 == "?" or c2 == "?" or c1 == c2


def find_possible_instrs(barcode):
    q = [(0, "", 0)]
    while q:
        _, instrs, i = heappop(q)
        if len(instrs) > len(barcode):
            assert False
        if instrs and all(map(is_equal, barcode, cycle(instrs))):
            return instrs
        for c in COLOURS[i:]:
            if is_equal(barcode[len(instrs)], c):
                heappush(q, (len(instrs) + 1, instrs + c, 0))


def part_1(barcodes):
    return sum(len(find_possible_instrs(barcode)) for barcode in barcodes)


def lengthen(s, length):
    return chain(s, "?" * (length - len(s)))


def part_2(barcodes):
    barcode = "".join(barcodes)
    for chunk_len in range(1, len(barcode) + 1):
        if all(
            all(map(is_equal, barcode, cycle(lengthen(chunk, chunk_len))))
            for chunk in batched(barcode, chunk_len)
        ):
            return chunk_len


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
