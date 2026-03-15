#!/bin/bash

while [ ! -f results.md ]; do
    kiro-cli chat \
        --agent kiro_default \
        --model claude-opus-4.6-1m \
        --trust-all-tools "$(cat ./prompt.md)" < /dev/null
done

