#!/usr/bin/env bash
# GitHub-hosted runner only: free disk space, install the pinned Lean, then run setup.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
sudo rm -rf /usr/local/lib/android /usr/share/dotnet /opt/ghc /usr/local/.ghcup
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o "$RUNNER_TEMP/elan-init.sh"
sh "$RUNNER_TEMP/elan-init.sh" -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
cd "$here/../../bridge"
lean --version                                # downloads the version named in lean-toolchain
toolchain=$(dirname "$(elan which lean)")     # real binaries, also for leanchecker
echo "$toolchain" >> "$GITHUB_PATH"
export PATH="$toolchain:$PATH"
command -v leanchecker
bash "$here/setup.sh"
df -h /
