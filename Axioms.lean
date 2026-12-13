import Conway.Sharp
import Conway.Sanity

/-! Prints the axioms used by the main theorems.  Expected for each of them:
`[propext, Classical.choice, Quot.sound]` (or a subset). -/

#print axioms Conway.cosmological
#print axioms Conway.cosmological_forever
#print axioms Conway.not_cosmological_23
#print axioms Conway.las_replicate_append
#print axioms Conway.common_decay
