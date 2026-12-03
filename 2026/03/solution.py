#!/usr/bin/env pypy3

EXPECTED_PART_1 = 5


def read_input(filename):
    with open(filename) as lines:
        return {
            (x, y)
            for y, line in enumerate(lines)
            for x, c in enumerate(line.strip())
            if c == "#"
        }


def part_1(trees):
    return sum(
        all(p in trees for p in [(x, y), (x, Y), (X, y), (X, Y)])
        for x, y in trees
        for X, Y in trees
        if x < X and y < Y and X - x == Y - y
    )


def test_part_1():
    puzzle_input = read_input("input_test")
    assert part_1(puzzle_input) == EXPECTED_PART_1


def main():
    trees = read_input("input")
    print(part_1(trees))


if __name__ == "__main__":
    main()
