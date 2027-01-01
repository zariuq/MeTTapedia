; Run with CeTTa's PeTTa reader. A missing result must fail the test,
; even if all the remaining answers are right.
!(import! &self system)
!(import! &self "../includes.metta")
!(import! &self "../module.metta")

(= (input:hyp $index)
   (mm0:module:proof (GOpenHyp $index) (MM0:L ()) (MM0:L ())))

(= (input:path $text)
   (mm0:includes:quoted-path "example" $text 0 (str:byte-length $text) ()))

!(let* (((Some (MM0:L (MM0:Hyp 0))) (input:hyp 0))
        ((Some (MM0:L (MM0:Hyp 17))) (input:hyp 17))
        (None (input:hyp -1))
        (None (input:hyp 1.5))
        (None (input:hyp "0"))
        ((MM0:IncludePathRead 9 "A.mm0") (input:path "\\x41.mm0\""))
        ((MM0:IncludePathRead 9 "\\x4Z.mm0") (input:path "\\x4Z.mm0\""))
        ((MM0:IncludeRefused (MM0:IncludePathNul 2)) (input:path "ab\\x00.mm0\"")))
   (system:exit 0))
!(system:exit 1)
