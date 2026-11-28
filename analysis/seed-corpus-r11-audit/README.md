# seed-corpus r1.1 audit: qbp-oppenheimer blind hand labels

20 items from `audit_items_blind_r11.json` (inter `97afd83`, sha `880ed988…4904`), six frozen categories (r1 pre-reg FROZEN-v1 l.82), rubric `relation-rubric-v1.txt` (`f950c385…ed23`).

**Read set.** The blind list, the grader inputs `s5_grader_inputs_A2/<paper>.grader_input.txt` (11 papers) and the rubric. I also read l.82 of the r1 FROZEN-v1 pre-reg, for the six category names only. I did NOT open `audit_draw_r11.json`, or any verifier, checker or L1 output.

**Disclosures.**
1. While searching for the category names, a grep hit showed two lines of the r1 report (`contextus-seed-corpus-r1-report.md` l.47, l.49). They hold round-1 aggregate grade counts. They have no item-level grades and nothing for round 1.1 or these 20 items.
2. My r1 spot-check (`analysis/seed-corpus-s5-spotcheck/`) graded other claims in W1778604937. None of them is one of these 20 (checked by script).

`oppenheimer_audit_labels_r11.json` is the submission. `oppenheimer_audit_reasons_r11.jsonl` holds one reason line per item.
