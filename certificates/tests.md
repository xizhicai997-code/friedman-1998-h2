# C1 Certificate Tamper / Corruption Tests

Independent negative tests run on temporary copies of `return/B00`, `return/B17`, and `return/B35` without modifying any original files.
Every tampered certificate was rejected by `local/replay.exe` with a non-zero exit code.

## Band B00

| Case | Outcome | Verifier diagnostic |
|---|---|---|
| `baseline_untouched` | PASS (rc=0) | `accepted` |
| `truncate_tail_2bytes` | REJECTED (rc=2) | `truncated triple` |
| `truncate_tail_1entry` | REJECTED (rc=2) | `truncated triple` |
| `append_tail_byte` | REJECTED (rc=2) | `tail trailing bytes` |
| `forge_tail_oob_id` | REJECTED (rc=2) | `triple id` |
| `forge_tail_wrong_id` | REJECTED (rc=2) | `triple collision` |
| `delete_first_segment` | REJECTED (rc=2) | `numeric field out of range or missing` |
| `forge_prefix_oob_id` | REJECTED (rc=2) | `numeric field out of range or missing` |
| `drop_last_prefix_row` | REJECTED (rc=2) | `first uncovered width 7037694` |
| `duplicate_prefix_row` | REJECTED (rc=2) | `redundant prefix` |

## Band B17

| Case | Outcome | Verifier diagnostic |
|---|---|---|
| `baseline_untouched` | PASS (rc=0) | `accepted` |
| `truncate_tail_2bytes` | REJECTED (rc=2) | `truncated triple` |
| `truncate_tail_1entry` | REJECTED (rc=2) | `truncated triple` |
| `append_tail_byte` | REJECTED (rc=2) | `tail trailing bytes` |
| `forge_tail_oob_id` | REJECTED (rc=2) | `triple id` |
| `forge_tail_wrong_id` | REJECTED (rc=2) | `triple sum` |
| `delete_first_segment` | REJECTED (rc=2) | `numeric field out of range or missing` |
| `forge_prefix_oob_id` | REJECTED (rc=2) | `numeric field out of range or missing` |
| `drop_last_prefix_row` | REJECTED (rc=2) | `first uncovered width 110376475` |
| `duplicate_prefix_row` | REJECTED (rc=2) | `redundant prefix` |

## Band B35

| Case | Outcome | Verifier diagnostic |
|---|---|---|
| `baseline_untouched` | PASS (rc=0) | `accepted` |
| `truncate_tail_2bytes` | REJECTED (rc=2) | `truncated triple` |
| `truncate_tail_1entry` | REJECTED (rc=2) | `truncated triple` |
| `append_tail_byte` | REJECTED (rc=2) | `tail trailing bytes` |
| `forge_tail_oob_id` | REJECTED (rc=2) | `triple id` |
| `forge_tail_wrong_id` | REJECTED (rc=2) | `triple sum` |
| `delete_first_segment` | REJECTED (rc=2) | `numeric field out of range or missing` |
| `forge_prefix_oob_id` | REJECTED (rc=2) | `numeric field out of range or missing` |
| `drop_last_prefix_row` | REJECTED (rc=2) | `first uncovered width 1591414327` |
| `duplicate_prefix_row` | REJECTED (rc=2) | `redundant prefix` |
