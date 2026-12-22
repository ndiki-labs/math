module
import all Erdos556External.SingletonBoundaryProfile

/-! Private #556, Christian Hissibini. Complete actual KR4.4 closure for
at least four unused cycle positions. Every faithful profile has a real
cycle consumer. Three-unused-position case and Upper remain OPEN.
Candidate until independent fresh replay/admission.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem Prepared.close_all_four_tail_profiles {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+5≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (z : Fin 4)
    (first : P.commonTail u (P.window.outer 0) z)
    (last : P.commonTail u (P.window.outer (Fin.last P.window.anchors)) z)
    (unique : ∀ i : Fin 4,P.commonTail u (P.window.outer 0) i ∨
      P.commonTail u (P.window.outer (Fin.last P.window.anchors)) i → i=z)
    (profile : P.CollisionProfile u z)
    (lastEdge : (if P.red_first then H else G).Adj u (P.window.outer (Fin.last P.window.anchors))) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  rcases P.close_or_three_exceptional_profiles covers room u inside avoid z first last unique profile with cycle | exceptional
  · exact cycle
  · by_cases anchor : (if P.red_first then H else G).Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset))
    · exact P.close_singleton_when_reserve_blue_last_anchor covers room u inside avoid z first last unique anchor
    · have redAnchor : (if P.red_first then G else H).Adj u
          (P.cycle (cycleStep P.window.base P.window.lastOffset)) := by
        rcases P.cover_red_blue covers u _ (P.outside u inside _) with red | blue
        · exact red
        · exact False.elim (anchor blue)
      rcases exceptional with code7 | code5 | code13
      · exact P.close_code10_code7_with_red_anchor covers room u inside avoid code7.1 code7.2.1 lastEdge redAnchor
      · exact P.close_code14_code5 covers room u inside avoid code5.1 code5.2.1 code5.2.2 lastEdge
      · exact P.close_code10_code13 covers room u inside avoid code13.1 code13.2.1 code13.2.2.1

theorem recruit_four_tail_closure {m : Nat} (six : 6≤m) (G H : Graph (3*m+1))
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noGodd : ¬ContainsExact G (2*m+1)) (noHodd : ¬ContainsExact H (2*m+1))
    (noGeven : ¬ContainsExact G (2*m+2)) (noHeven : ¬ContainsExact H (2*m+2)) :
    ∃ P : Prepared G H m,
      P.window.lastOffset+4≤P.length ∧ P.window.lastOffset+2≤2*P.window.anchors ∧
      (P.window.anchors+1<m → P.length≤P.window.lastOffset+6 ∧
        (P.length=P.window.lastOffset+6 →
          ∃ k,P.path.vertex k=P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)))) ∧
      (P.window.lastOffset+5≤P.length → ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4)) := by
  obtain ⟨P,span,closing⟩ := recruit_closure_or_faithful_profile six G H covers noGodd noHodd noGeven noHeven
  have bounds := P.window.last_offset_bounds P.four
  refine ⟨P,bounds.1,bounds.2,span,?_⟩
  intro room
  obtain ⟨u,inside,avoid,either⟩ := closing room
  rcases either with cycle | ⟨_,lastEdge,z,first,last,unique,profile⟩
  · exact cycle
  · exact P.close_all_four_tail_profiles covers room u inside avoid z first last unique profile lastEdge

#check recruit_four_tail_closure
#print axioms recruit_four_tail_closure
end Erdos556External.AlternatingCycleWindow
