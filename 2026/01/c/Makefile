ifneq (, $(shell command -v panko))
ifeq ($(origin CC), default)
	CC = panko
endif
endif

ifeq ($(CC), panko)
	CFLAGS ?= -g
else
	CFLAGS ?= \
		-g \
		-std=c23 \
		-Wall \
		-Wextra \
		-Wconversion \
		-pedantic \
		-O3 \
		-march=native \
		-mtune=native
endif

run: build
	@./solution

build: solution
	@:

solution: solution.c
	$(CC) $(CFLAGS) -o $@ $<

language:
	@echo c

.PHONY: clean
clean:
	rm -f solution
