module
import all Erdos556External.RedReservoirCaps
import all Erdos556External.ExteriorEdgeCycle

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-SEPARATIONS-ET-CHEMINS.md, complete D,W,T connector. Starting
from actual reservoirs, prove the high-family cap, recruit T\X, force it
to be a red clique using the constructed green return, and obtain a real
target cycle. Recruiting these reservoirs from the cleaned cut remains
upstream. In particular no palette is imposed inside W.
-/
namespace Erdos556External.ReservoirCliqueObstruction

open Erdos556 CommonNeighbourPools

theorem impossible {N m ell : Nat} (two : 2 ≤ m) (positive : 0 < ell)
    (R D W T : List (Fin N))
    (distinctR : R.Nodup) (distinctD : D.Nodup) (distinctW : W.Nodup) (distinctT : T.Nodup)
    (apart : ∀ d ∈ D,∀ w ∈ W,d ≠ w)
    (familyOutside : ∀ w ∈ D++W,∀ r ∈ R,w ≠ r)
    (outside : ∀ x ∈ T,∀ y ∈ (D++W)++R,x ≠ y)
    (dRoom : ell+1 ≤ D.length) (wRoom : 2*ell+1 ≤ W.length)
    (wUpper : W.length ≤ m) (size : D.length+W.length+ell=2*m+1)
    (tSize : 2*m+ell ≤ T.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (clique : ∀ d ∈ D,∀ e ∈ D,d ≠ e → colour d e=red)
    (cut : ∀ d ∈ D,∀ w ∈ W,colour d w=red)
    (cutPalette : ∀ x ∈ T,∀ w ∈ W,colour x w=red ∨ colour x w=green)
    (internalPalette : ∀ x ∈ T,∀ y ∈ T,x ≠ y → colour x y=red ∨ colour x y=green)
    (codegrees : ∀ w ∈ D++W,∀ z ∈ D++W,w ≠ z → m-1 ≤ (common R colour green w z).length)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) : False := by
  have free : ¬ MonochromaticCycle (D.length+W.length+ell) colour := by rwa [size]
  have tD : ∀ x ∈ T,∀ d ∈ D,x ≠ d :=
    fun x hx d hd => outside x hx d (List.mem_append_left _ (List.mem_append_left _ hd))
  have tW : ∀ x ∈ T,∀ w ∈ W,x ≠ w :=
    fun x hx w hw => outside x hx w (List.mem_append_left _ (List.mem_append_right _ hw))
  have balance : W.length-2*ell ≤ D.length-ell := by omega
  obtain ⟨rest,restDistinct,subset,loss,degree⟩ := RedReservoirCaps.actual_green_remainder positive D W T
    distinctD distinctW distinctT apart tD tW dRoom wRoom balance colour symmetric red green different
    cutPalette clique cut free
  have familyDistinct : (D++W).Nodup := List.nodup_append.mpr ⟨distinctD,distinctW,apart⟩
  have enough : m ≤ (D++W).length := by simp only [List.length_append];omega
  have redClique : ∀ x ∈ rest,∀ y ∈ rest,x ≠ y → colour x y=red := by
    intro x hx y hy differentXY
    rcases internalPalette x (subset hx) y (subset hy) differentXY with redEdge | greenEdge
    · exact redEdge
    · exact False.elim (cycleFree (ExteriorEdgeCycle.cycle_from_two_attachments two R (D++W) W
        distinctR familyDistinct distinctW (fun w hw => List.mem_append_right _ hw) enough
        colour symmetric green familyOutside codegrees x y differentXY greenEdge
        (outside x (subset hx)) (outside y (subset hy)) (degree x hx) (degree y hy)))
  have enoughRest : 2*m+1 ≤ rest.length := by omega
  exact cycleFree (CliqueInsertion.clique_exact_cycle (by omega) rest restDistinct enoughRest colour red redClique)

#check impossible
#print axioms impossible

end Erdos556External.ReservoirCliqueObstruction
