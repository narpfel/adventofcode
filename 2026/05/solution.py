#!/usr/bin/env python3

from itertools import product

EXPECTED_PART_1 = 4268
EXPECTED_PART_2 = 35332647


def parse_button(button):
    button = button.lstrip("[").rstrip("]")
    try:
        value = int(button)
        return lambda display: display * 10 + value
    except ValueError:
        if "->" in button:
            value, _, replacement = button.partition("->")
            return lambda display: int(str(display).replace(value, replacement))
        elif button.startswith("*"):
            factor = int(button.removeprefix("*"))
            return lambda value: value * factor
        elif button.startswith("/"):
            divisor = int(button.removeprefix("/"))
            return lambda value: value // divisor
        elif button == "oct":
            return lambda value: int(f"{value:o}")
        elif button == "bksp":
            return lambda value: value // 10
        else:
            assert False, button


def read_input(filename):
    with open(filename) as lines:
        return [parse_button(button) for button in lines.read().split()]


def part_1(buttons):
    values = set()
    for button_presses in product(buttons, repeat=3):
        value = 0
        for button in button_presses:
            value = button(value)
        values.add(value)
    return sum(values)


def part_2(buttons):
    values = set()
    todo = [0]
    while todo:
        display = todo.pop()
        if display in values:
            continue
        values.add(display)
        for button in buttons:
            new_display = button(display)
            if new_display < 10_000:
                todo.append(new_display)
    return sum(values)


def test_part_1():
    puzzle_input = read_input("input_test")
    assert part_1(puzzle_input) == EXPECTED_PART_1


def test_part_2():
    puzzle_input = read_input("input_test")
    assert part_2(puzzle_input) == EXPECTED_PART_2


def main():
    buttons = read_input("input")
    print(part_1(buttons))
    print(part_2(buttons))


if __name__ == "__main__":
    main()
