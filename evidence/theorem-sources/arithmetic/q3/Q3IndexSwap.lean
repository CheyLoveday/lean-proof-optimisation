import Q3Phase

set_option maxRecDepth 100000

namespace Q3RegularDecoder

open R110CoupledCarryProbe
open FusedH3
open Q3Decoder

theorem index_swap_even (n r d : Nat) (_hn : 0 < n) (hr : r < n) :
    compact (2 * n) (r + 2 * n * d) = r + 6 * n * d := by
  have hg := grid_index (2 * n) r d (by omega)
  unfold compact
  rw [hg.1, hg.2]
  ac_rfl

theorem index_swap_odd (n r d : Nat) (_hn : 0 < n) (hr : r < n) :
    compact (2 * n) (r + n + 2 * n * d) = r + n + 6 * n * d := by
  have hg := grid_index (2 * n) (r + n) d (by omega)
  unfold compact
  rw [hg.1, hg.2]
  ac_rfl

#print axioms index_swap_even
#print axioms index_swap_odd

end Q3RegularDecoder
