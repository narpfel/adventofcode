#!/usr/bin/env python3

import math

EXPECTED_PART_1 = "dceacbed"
EXPECTED_PART_2 = "edebcaac"


def read_input(filename):
    with open(filename) as lines:
        _, _, seed = next(lines).strip().partition(": ")
        _, _, start = next(lines).partition(": ")
        _, _, length = next(lines).partition(": ")
        return seed, int(start), int(length)


def compute_password(seed, start, length):
    password = list(seed)
    n = 0
    while len(password) < start + length:
        password.extend(reversed(password[n:n + n + 1]))
        n += 1
    return "".join(password[start - 1:start - 1 + length])


def part_1(parameters):
    seed, start, length = parameters
    return compute_password(seed, start, length)


def find_last_range(seed, start, password_len):
    n = int(math.ceil(-1/2 + math.sqrt(1/4 + 2 * (start + password_len))))
    length = len(seed) + n * (n - 1) // 2
    return length, range(n - 1, n + n)


def part_2(parameters):
    seed, start, length = parameters
    start += 100_000_000_000_000
    last_range_start_index, last_range = find_last_range(seed, start, length)
    password = list(seed)
    n = 0
    while len(password) < last_range.stop:
        password.extend(reversed(password[n:n + n + 1]))
        n += 1
    s = "".join(reversed(password[last_range.start:last_range.stop]))
    start %= last_range_start_index
    return s[start:start + length]


def test_part_1():
    puzzle_input = read_input("input_test")
    assert part_1(puzzle_input) == EXPECTED_PART_1


def test_part_2():
    puzzle_input = read_input("input_test")
    assert part_2(puzzle_input) == EXPECTED_PART_2


def main():
    parameters = read_input("input")
    print(part_1(parameters))
    print(part_2(parameters))


if __name__ == "__main__":
    main()
