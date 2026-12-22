module
import all Erdos556.LowBandStructure798

/-! Private #556, Christian Hissibini.
Source r85, threshold798 / separated recruitment branch: small green
cross-codegrees force internal codegree>m+7 in BOTH colours. The red bound
is derived from the green opposite witness and the actual bicoloured cut;
no independent red low-degree-band premise is silently introduced.
-/
namespace Erdos556.SeparatedBand798

open CommonNeighbourPools ReserveWindow798 LowBandStructure798

theorem three_cover_count (vertices : List V) (p q r s : V → Bool)
    (cover : ∀ x ∈ vertices, p x=true → (q x || r x || s x)=true) :
    (vertices.filter p).length ≤ (vertices.filter q).length+
      (vertices.filter r).length+(vertices.filter s).length := by
  have first := ReservePools.filter_length_mono vertices p (fun x => q x || r x || s x) cover
  have outer := FiniteReserves.filter_or_bound vertices (fun x => q x || r x) s
  have inner := FiniteReserves.filter_or_bound vertices q r
  omega

theorem opposite_common_count {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N)
    (red green : Fin 3) (u v w : Fin N)
    (cutU : ∀ x ∈ vertices, colour u x=red ∨ colour u x=green)
    (cutV : ∀ x ∈ vertices, colour v x=red ∨ colour v x=green) :
    (neighbours vertices colour green w).length ≤
      (common vertices colour green u w).length+(common vertices colour green v w).length+
      (common vertices colour red u v).length := by
  apply three_cover_count vertices
    (fun x => decide (colour w x=green))
    (fun x => decide (colour u x=green) && decide (colour w x=green))
    (fun x => decide (colour v x=green) && decide (colour w x=green))
    (fun x => decide (colour u x=red) && decide (colour v x=red))
  intro x hx hw
  have gw : colour w x=green := of_decide_eq_true hw
  by_cases gu : colour u x=green
  · simp [gu, gw]
  · by_cases gv : colour v x=green
    · simp [gv, gw]
    · have ru : colour u x=red := (cutU x hx).resolve_right gu
      have rv : colour v x=red := (cutV x hx).resolve_right gv
      simp [ru, rv]

theorem opposite_codegree_798 {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices : List (Fin N)) (colour : EdgeColouring N) (red green : Fin 3) (u v w : Fin N)
    (cutU : ∀ x ∈ vertices, colour u x=red ∨ colour u x=green)
    (cutV : ∀ x ∈ vertices, colour v x=red ∨ colour v x=green)
    (dw : 1000*vertices.length ≤ 2000*(neighbours vertices colour green w).length+740*m)
    (uw : (common vertices colour green u w).length ≤ 305)
    (vw : (common vertices colour green v w).length ≤ 305)
    (cutOrder : 2*(minimumOrder m+134) ≤ vertices.length) :
    m+8 ≤ (common vertices colour red u v).length := by
  have bound := opposite_common_count vertices colour red green u v w cutU cutV
  have margin := internal_margin_798 m vertices.length lower upper cutOrder
  omega

theorem separated_both_colours {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices left right : List (Fin N)) (colour : EdgeColouring N) (red green : Fin 3)
    (a b : Fin N) (leftNonempty : a ∈ left) (rightNonempty : b ∈ right)
    (band : ∀ u ∈ left++right, 1000*vertices.length ≤
      2000*(neighbours vertices colour green u).length+740*m)
    (cut : ∀ u ∈ left++right, ∀ x ∈ vertices, colour u x=red ∨ colour u x=green)
    (smallCross : ∀ u ∈ left, ∀ v ∈ right, (common vertices colour green u v).length ≤ 305)
    (cutOrder : 2*(minimumOrder m+134) ≤ vertices.length) :
    (∀ u ∈ left, ∀ v ∈ left,
      m+8 ≤ (common vertices colour green u v).length ∧
      m+8 ≤ (common vertices colour red u v).length) ∧
    (∀ u ∈ right, ∀ v ∈ right,
      m+8 ≤ (common vertices colour green u v).length ∧
      m+8 ≤ (common vertices colour red u v).length) := by
  have build (u v w : Fin N)
      (hu : u ∈ left++right) (hv : v ∈ left++right) (hw : w ∈ left++right)
      (uw : (common vertices colour green u w).length ≤ 305)
      (vw : (common vertices colour green v w).length ≤ 305) :
      m+8 ≤ (common vertices colour green u v).length ∧
      m+8 ≤ (common vertices colour red u v).length := by
    exact ⟨internal_codegree_798 m lower upper vertices colour green u v w
      (band u hu) (band v hv) (band w hw) uw vw cutOrder,
      opposite_codegree_798 m lower upper vertices colour red green u v w
        (cut u hu) (cut v hv) (band w hw) uw vw cutOrder⟩
  constructor
  · intro u hu v hv
    exact build u v b (List.mem_append_left right hu) (List.mem_append_left right hv)
      (List.mem_append_right left rightNonempty) (smallCross u hu b rightNonempty)
      (smallCross v hv b rightNonempty)
  · intro u hu v hv
    apply build u v a (List.mem_append_right left hu) (List.mem_append_right left hv)
      (List.mem_append_left right leftNonempty)
    · simpa only [common_symm vertices colour green u a] using smallCross a leftNonempty u hu
    · simpa only [common_symm vertices colour green v a] using smallCross a leftNonempty v hv

end Erdos556.SeparatedBand798
