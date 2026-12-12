#!/usr/bin/env bash
# Write an OpenTheory article as calls of the article reader, one a line.
#
# Classification: untrusted source adapter (the lexical part: it frames
# lines, decodes names, and computes nothing else).
#
#   tools/article_commands.sh ARTICLE NAME > COMMANDS.metta
#
# A line that starts with a double quote is a name, a line of digits a
# number, any other word a command; comment lines and blank lines go.  A
# number with the dictionary command after it is one call: "K def" is
# (ot:def K), "K ref" is (ot:ref K), "K remove pop" is (ot:forget K), any
# other "K remove" is (ot:take K).  One call a line lets the kernel's host
# free its memory between commands.
#
# A name is written by its key (ArticleNames.key): its components joined by
# dots, with a dot or a backslash inside a component after a backslash.  In
# the article a backslash quotes the next character (a quote, a backslash, a
# dot; n and t for a newline and a tab, which the key keeps as written) and a
# bare dot separates components.  A name with more than one component is
# (ot:qualified-name KEY), a name with one is (ot:name KEY).
set -eu
article=$1
name=$2
printf '!(ot:begin "%s")\n' "$name"
awk '
  function flush_number() { if (have) { print "!(ot:num " number ")"; have = 0 } }
  function flush_take() { if (taking) { print "!(ot:take " taken ")"; taking = 0 } }
  function name_call(line,   text, i, c, d, key, qualified) {
    text = substr(line, 2, length(line) - 2)
    key = ""; qualified = 0; i = 1
    while (i <= length(text)) {
      c = substr(text, i, 1)
      if (c == "\\") {
        d = substr(text, i + 1, 1); i += 2
        if (d == "\"") key = key "\\\""
        else if (d == "\\") key = key "\\\\\\\\"
        else key = key "\\\\" d
      } else {
        if (c == ".") qualified = 1
        key = key c; i++
      }
    }
    return (qualified ? "!(ot:qualified-name \"" : "!(ot:name \"") key "\")"
  }
  /^[[:space:]]*#/ || /^[[:space:]]*$/ { next }
  { sub(/[[:space:]]+$/, "") }
  taking && $0 == "pop" { print "!(ot:forget " taken ")"; taking = 0; next }
  { flush_take() }
  /^[0-9]+$/ { flush_number(); number = $0; have = 1; next }
  have && $0 == "def" { print "!(ot:def " number ")"; have = 0; next }
  have && $0 == "ref" { print "!(ot:ref " number ")"; have = 0; next }
  have && $0 == "remove" { taken = number; taking = 1; have = 0; next }
  { flush_number() }
  /^"/ { print name_call($0); next }
  { print "!(ot:cmd " $0 ")" }
  END { flush_take(); flush_number() }
' "$article"
printf '!(ot:end)\n'
