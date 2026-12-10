# Getting started with VS Code

This page will get you set up using Verus in VS Code using the [verus-analyzer](https://github.com/verus-lang/verus-analyzer) extension. Note that verus-analyzer is **very experimental.**

## 1. Create a Rust crate

Install [cargo](https://doc.rust-lang.org/cargo/getting-started/installation.html) if you
haven't yet.
Find a scratch directory to use, and run:

```
cargo init verus_test
```

This will create the following files:

 * `verus_test/Cargo.toml`
 * `verus_test/src/main.rs`

## 2. Install verus-analyzer via VS Code

Open VS Code and install verus-analyzer through the VS Code marketplace.

## 3. Open your workspace in VS Code.

Go to `File > Open Folder` and select the `verus_test` directory.

## 4. Disable rust-analyzer

If you have rust-analyzer installed, you'll want to disable it, as it is redundant and (without the proper configuration) will result in additional errors that you won't want to see.

To disable rust-analyzer, go to the extensions panel, find rust-analyzer, click the
gear icon, and select **"Disable (Workspace)"**. (This will disable rust-analyzer only
for the current workspace.)
Then click the blue **"Restart Extensions"** button that appears.

(Alternatively, see [step 8](#8-using-stock-rust-analyzer-instead-of-verus-analyzer)
to configure rust-analyzer for Verus instead.)

## 5. Test that Verus is working.

Within your `verus_test` project, navigate to the `src/main.rs` file. Paste in the following:

```rust
use vstd::prelude::*;

verus! {

spec fn min(x: int, y: int) -> int {
    if x <= y {
        x
    } else {
        y
    }
}

fn main() {
    assert(min(10, 20) == 10);
    assert(min(-10, -20) == -20);
    assert(forall|i: int, j: int| min(i, j) <= i && min(i, j) <= j);
    assert(forall|i: int, j: int| min(i, j) == i || min(i, j) == j);
    assert(forall|i: int, j: int| min(i, j) == min(j, i));
    assert(forall|i: int, j: int| min(i, j) == min(i, i));
}

} // verus!
```

Save the file in order to trigger verus-analyzer.

This program has an error which Verus should detect.
If everything is working correctly, you should see an error from Verus on the final `assert` line:

![Screenshot of VS Code indicating an error on the file source line](graphics/verus-analyzer-error-example.png)

If you click the link, "Click for full compiler diagnostic", you should see an error like:

```
error: assertion failed
  --> verus_test/src/main.rs:19:12
   |
19 |     assert(forall|i: int, j: int| min(i, j) == min(i, i));
   |            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ assertion failed
```

Delete this line, and now Verus should say that the file verifies successfully.

## 6. Learn more about the verus-analyzer extension.

See [the verus-analyzer README](https://github.com/verus-lang/verus-analyzer) for more information and tips on using verus-analyzer.

## 7. Learn more about Verus

[Continue with the tutorial](./verus_macro_intro.md), starting with an explanation of the `verus!` macro from the above example.

## 8. Using stock rust-analyzer instead of verus-analyzer

If you prefer to keep the standard rust-analyzer extension (instead of disabling it
as in step 4), you can configure it to understand Verus code. Add the settings below
to your workspace `.vscode/settings.json`.

### Required settings

1. **Expand Verus ghost code.** Pass the Verus `cfg` flags to rust-analyzer and set
   `VERUS_RUST_ANALYZER=1`, which tells the Verus proc macros to keep ghost code
   (rust-analyzer cannot evaluate `cfg!` through the proc-macro bridge):

   ```json
   "rust-analyzer.cargo.cfgs": ["verus_keep_ghost", "verus_keep_ghost_body"],
   "rust-analyzer.cargo.extraEnv": {
       "RUSTC_BOOTSTRAP": "1",
       "RUSTFLAGS": "--cfg verus_keep_ghost --cfg verus_only",
       "VERUS_RUST_ANALYZER": "1"
   },
   "rust-analyzer.server.extraEnv": {
       "VERUS_RUST_ANALYZER": "1"
   },
   ```

2. **Enable proc-macro expansion**, so that `verus!` and the Verus attributes are expanded:

   ```json
   "rust-analyzer.cargo.buildScripts.enable": true,
   "rust-analyzer.procMacro.enable": true,
   "rust-analyzer.procMacro.attributes.enable": true,
   ```

`VERUS_RUST_ANALYZER` requires a version of `verus_builtin_macros` that supports it.
If your dependency comes from crates.io, point it at a local Verus checkout with a
`[patch.crates-io]` section in a Cargo config file, and pass that file to
rust-analyzer via `rust-analyzer.cargo.configPath`.

### Optional settings

1. **Show verification errors on save.** Run `cargo verus check` as the check command.
   Clear the variables set above so they do not interfere with Verus's own flags:

   ```json
   "rust-analyzer.check.overrideCommand": ["cargo", "verus", "check", "--message-format=json"],
   "rust-analyzer.check.extraEnv": {
       "VERUS_RUST_ANALYZER": "",
       "RUSTFLAGS": "",
       "RUSTC_BOOTSTRAP": ""
   },
   ```

2. **Suppress spurious diagnostics** for Verus-internal attributes:

   ```json
   "rust-analyzer.diagnostics.disabled": ["unresolved-macro-call"],
   ```

3. **Pin the toolchain** to the one Verus was built with (see `rust-toolchain.toml`
   in the Verus repository) by adding `"RUSTUP_TOOLCHAIN": "<version>"` to both
   `rust-analyzer.cargo.extraEnv` and `rust-analyzer.server.extraEnv`.

### Complete example

```jsonc
{
    "rust-analyzer.cargo.cfgs": [
        "verus_keep_ghost",
        "verus_keep_ghost_body"
    ],
    "rust-analyzer.cargo.extraEnv": {
        "RUSTUP_TOOLCHAIN": "1.100.1",
        "RUSTC_BOOTSTRAP": "1",
        "RUSTFLAGS": "--cfg verus_keep_ghost --cfg verus_only",
        "VERUS_RUST_ANALYZER": "1"
    },
    // Use a separate target directory so rust-analyzer does not invalidate your builds.
    "rust-analyzer.cargo.targetDir": true,
    "rust-analyzer.cargo.buildScripts.enable": true,
    "rust-analyzer.cargo.buildScripts.overrideCommand": [
        "cargo",
        "verus",
        "build",
        "--message-format=json"
    ],
    "rust-analyzer.procMacro.enable": true,
    "rust-analyzer.procMacro.attributes.enable": true,
    "rust-analyzer.server.extraEnv": {
        "RUSTUP_TOOLCHAIN": "1.100.1",
        "VERUS_RUST_ANALYZER": "1"
    },
    "rust-analyzer.check.overrideCommand": [
        "cargo",
        "verus",
        "check",
        "--message-format=json"
    ],
    "rust-analyzer.check.extraEnv": {
        "VERUS_RUST_ANALYZER": "",
        "RUSTFLAGS": "",
        "RUSTC_BOOTSTRAP": ""
    },
    // Suppresses errors for verus::internal attributes.
    "rust-analyzer.diagnostics.disabled": [
        "unresolved-macro-call"
    ]
}
```