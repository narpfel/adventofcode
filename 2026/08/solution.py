#!/usr/bin/env python3

EXPECTED_PART_1 = "dceacbed"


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


def test_part_1():
    puzzle_input = read_input("input_test")
    assert part_1(puzzle_input) == EXPECTED_PART_1


def main():
    parameters = read_input("input")
    print(part_1(parameters))


if __name__ == "__main__":
    main()
