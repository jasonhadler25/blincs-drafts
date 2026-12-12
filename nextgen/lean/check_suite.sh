#!/bin/sh
# Build in a fresh directory. Run from any directory with sh check_suite.sh ...
set -eu
cd "$(dirname "$0")"
case ${1:-all} in
    lean|hol|binomial|appendix|all) mode=${1:-all} ;;
    *) echo 'usage: sh check_suite.sh [lean|hol|binomial|appendix|all]' >&2; exit 2 ;;
esac
base=${TMPDIR:-$HOME/tmp}
mkdir -p "$base"
work=$(mktemp -d "$base/slincs-check.XXXXXXXX")
trap 'rm -rf "$work"' EXIT

check_lean() {
    export LEAN_PATH="$work"
    lean --version
    count=0
    for m in S1_Formal SlincsV2Fors SlincsV2Reduction SlincsV2EndToEnd SlincsV2Prob \
             SlincsV2MuNa SlincsV2Log SlincsV2Registration SlincsV2Views SlincsV2Sampling \
             SlincsV2Targets SlincsV2Capped SlincsV2Wire; do
        log="$work/$m.log"
        if ! lean -DwarningAsError=true -o "$work/$m.olean" "$m.lean" >"$log" 2>&1; then
            tail -100 "$log" >&2; exit 1
        fi
        n=$(grep -c '^#print axioms ' "$m.lean")
        awk -v n="$n" '
          /does not depend on any axioms$/ { seen++; next }
          /depends on axioms: / {
            seen++; sub(/^.*depends on axioms: /, "")
            if ($0 !~ /^\[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\]$/) {
              print "unexpected dependency: " $0; bad=1
            }
          }
          END { if (seen!=n || bad) exit 1 }
        ' "$log" || { tail -60 "$log" >&2; exit 1; }
        count=$((count+n))
        printf '[Lean] %-24s %s\n' "$m" "$n"
    done
    test "$count" = 221
    printf '[Lean] %s audited statements\n' "$count"
}

# An interactive OCaml toplevel can exit 0 even if a phrase failed.
# Only emit the sentinel after every use_file and kernel audit succeeded.
check_hol() {
    group=$1; shift
    input="$work/$group.in"; log="$work/$group.log"
    {
        printf 'let files = ['
        for f do printf '"%s.ml";' "$f"; done
        printf '] ;;\n'
        printf '%s\n' 'List.iter (fun f -> if not (Toploop.use_file Format.std_formatter f) then failwith f) files; if List.length (axioms ()) = 3 && set_eq (axioms ()) [ETA_AX;SELECT_AX;INFINITY_AX] then print_endline "SLINCS_CHECK_OK" else failwith "axioms";;'
    } >"$input"
    if ! LINE_EDITOR=env hol.sh <"$input" >"$log" 2>&1 ||
       grep -Eq 'Exception:|Error:|Stack overflow|Parse error|Error in included file' "$log" ||
       ! grep -Eq '^(# )?SLINCS_CHECK_OK$' "$log"; then
        grep -nE 'Exception:|Error:|Stack overflow|Parse error|Error in included file' "$log" >&2 || :
        tail -60 "$log" >&2; exit 1
    fi
    grep -E '\[HOL-AUDIT\]|HOL_END_TO_END_AUDIT|\[SL-AUDIT\]|ALL 12/12|FORS EXACT HOL' "$log"
    case $group in
        hol) grep -q 'M25-M32: 147 closed theorems' "$log"
             grep -q 'HOL_END_TO_END_AUDIT: 47' "$log"
             grep -q '25/25 theorems verified' "$log" ;;
        appendix) grep -q 'ALL 12/12' "$log" ;;
        binomial) grep -q 'FORS EXACT HOL LIGHT AUDIT PASSED: 20' "$log" ;;
    esac
    printf '[HOL Light] %s passed\n' "$group"
}

if [ "$mode" = lean ] || [ "$mode" = all ]; then check_lean; fi
if [ "$mode" = hol ] || [ "$mode" = all ]; then
    check_hol hol s1_formal slincs_v2_end_to_end slincs_v2_prob slincs_v2_log slincs_v2_registration \
        slincs_v2_views slincs_v2_sampling slincs_v2_targets slincs_v2_unique slincs_v2_capped \
        slincs_v2_packed slincs_v2_early slincs_v2_mu_na slincs_v2_audit
fi
if [ "$mode" = appendix ] || [ "$mode" = all ]; then check_hol appendix slincs_v2_reduction; fi
if [ "$mode" = binomial ] || [ "$mode" = all ]; then check_hol binomial slincs_v2_fors; fi
