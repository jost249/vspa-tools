# FECU command rules

The FECU is the LA9310's fixed-function unit for forward error correction: LDPC and convolutional codes,
scrambler, interleaver. A program writes its registers with `mvip` and starts a command with a write to
`CTRL`. `vspa-check` (rule F1-fecu-command) compares the register contents with the rules in
`VspaModel/Fecu/Config.lean`. The encoder and decoder models, and the tests `tests/fecu`, are part of a
larger model and not in this repository.

## Rules

`accepts` takes the registers as they are at the write to `CTRL`. `violations` names the broken rules. Each rule has its evidence in the
source: seen on the ISS, on one board, on both, or `none`. `none` means that nobody saw harm, but nobody saw it work either, or that it
is right on the ISS and not tried on the chip. The model covers a command for one whole block with one stream, started at once.

| Rules | A violation does this |
|---|---|
| `decode-limit` | none seen: the measured decodes had limits from 1 to 63 passes |
| `queue-output` | an LDPC decode computes and its result is discarded (chip). A convolutional decode writes its result either way (measured on one board) |
| `decode-no-deinterleaver`, `decode-no-descrambler`, `ldpc-decoder-on`, `dmem-interface` | the decode gives nothing or wrong bits (chip) |
| `decode-sizes`, `read-count` | a convolutional decode with a count too small waits for ever on the chip; the ISS ends, with wrong bits. An encode gives wrong bits on the ISS. Other cases were not tried on the chip |
| `no-reset`, `immediate-start`, `whole-block`, `one-stream`, `one-bcc-encoder`, `no-transpose` | no end, wrong bits, or the ISS crashes |
| `whole-words`, `scrambler-seed`, `ldpc-…`, `bcc-…`, `coded-bits`, `tail-fits`, `tone-mapping-size`, `interleaver-size` | wrong bits, or the ISS crashes |
| `modulation-groups` | the output is cut to whole groups of `max(1, bits per carrier / 2)` bits, even with the interleaver off (ISS). Found by the test |
| `puncture-pattern` | wrong bits (ISS and chip). The table in the vendor driver's `doc/fecu.md` gives length 3 for rate 2/3 (mask 7). It has to be 4, as the driver's code has it |
| `buffers` | none seen: with the output over the input the ISS is right, as it does a whole command at once. The chip was not tried |

The four mistakes that cost time on boards are examples in `Config.lean` and are refused by `decide`.

One case is accepted with a warning: a start or end state over 31 (`decode-state-iss-differs`: the chip uses all six
bits, the ISS drops the highest one).

Names and places of the registers and fields are those of the public header `vspa-lib/fecu/include/ipreg_fecu.h` in
nxp-qoriq/la931x_vspa_common (BSD-3-Clause or GPL-2.0). The behaviour behind the rules was found with commands on the ISS
and on one chip.
