# The tool comes from `PATH`: `lake`.

.PHONY: build clean

build:
	lake build

clean:
	rm -rf build
	lake clean
