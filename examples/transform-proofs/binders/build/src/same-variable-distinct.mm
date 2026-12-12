$( Two variables of one axiom replaced by the same variable: allowed in Metamath unless a
   distinct-variable condition forbids it. $)
$c |- wff set = $.
$v x y z $.
vx $f set x $.
vy $f set y $.
vz $f set z $.
weq $a wff x = y $.
refl $a |- x = x $.
${
  $d x y $.
  sym.1 $e |- x = y $.
  sym $a |- y = x $.
$}
same $p |- z = z $= vz vz vz refl sym $.
