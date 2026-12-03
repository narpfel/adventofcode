#!/usr/bin/env pypy3

EXPECTED_PART_1 = 5
EXPECTED_PART_2 = 6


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


def part_2(trees):
    def rotated_corners(x, y, X, Y):
        dx = X - x
        dy = Y - y
        return [(x, y), (X, Y), (X - dy, Y + dx), (x - dy, y + dx)]

    return part_1(trees) + sum(
        all(p in trees for p in rotated_corners(x, y, X, Y))
        for x, y in trees
        for X, Y in trees
        if x < X and y < Y
    )


def test_part_1():
    puzzle_input = read_input("input_test")
    assert part_1(puzzle_input) == EXPECTED_PART_1


def test_part_2():
    puzzle_input = read_input("input_test_2")
    assert part_2(puzzle_input) == EXPECTED_PART_2


def main():
    trees = read_input("input")
    print(part_1(trees))
    print(part_2(trees))


if __name__ == "__main__":
    main()
