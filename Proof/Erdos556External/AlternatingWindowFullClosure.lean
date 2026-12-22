module
import all Erdos556External.ShortTailSingletonConsumers

/-! Private #556, Christian Hissibini. Full needed KR4.4 closure on the
same recruited window retaining4.3. Candidate pending fresh/native replay.+-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem Prepared.close_three_tail {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (boundary : P.window.lastOffset+4=P.length) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+3) ∨
      ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  apply Classical.byContradiction
  intro missing
  have noOdd : ¬ContainsExact (if P.red_first then H else G) (2*P.window.anchors+3) :=
    fun cycle => missing (Or.inl cycle)
  have noEven : ¬ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) :=
    fun cycle => missing (Or.inr cycle)
  obtain ⟨fresh,_,inE,_,avoid⟩ := P.reserves 1 (by have := P.stock;have := P.window.bounded;omega)
  let u := fresh 0
  have uIn : u∈P.E := inE 0
  have uAvoid : ∀ k,u≠P.path.vertex k := avoid 0
  rcases P.short_residual_of_no_closure covers (by omega) u uIn uAvoid noOdd noEven with
    direct | ⟨z,first,last,unique,redFirst,redLast⟩
  · rcases P.short_direct_profiles covers u uIn direct.2.2 with typeTwo | typeFive
    · exact noEven (P.close_short_direct_two_five covers (by omega) u uIn uAvoid
        typeTwo.1 typeTwo.2.1 typeTwo.2.2 direct.2.1)
    · exact noOdd (P.close_short_direct_endpoints_two covers (by omega) u uIn uAvoid
        typeFive.2.1 typeFive.2.2 direct.1 direct.2.1)
  · rcases P.short_singleton_profiles covers u uIn uAvoid z first last unique redFirst redLast with
      typeTwo | typeSeven
    · exact noEven (P.close_short_singleton_two_seven covers boundary u uIn uAvoid
        typeTwo.1 typeTwo.2.1 typeTwo.2.2)
    · exact P.short_singleton_endpoints_two_impossible covers u uIn uAvoid
        typeSeven.2.1 typeSeven.2.2 redFirst redLast

theorem recruit_full_window_closure {m : Nat} (six : 6≤m) (G H : Graph (3*m+1))
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noGodd : ¬ContainsExact G (2*m+1)) (noHodd : ¬ContainsExact H (2*m+1))
    (noGeven : ¬ContainsExact G (2*m+2)) (noHeven : ¬ContainsExact H (2*m+2)) :
    ∃ P : Prepared G H m,
      P.window.lastOffset+4≤P.length ∧ P.window.lastOffset+2≤2*P.window.anchors ∧
      (P.window.anchors+1<m → P.length≤P.window.lastOffset+6 ∧
        (P.length=P.window.lastOffset+6 →
          ∃ k,P.path.vertex k=P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)))) ∧
      (P.window.lastOffset+5≤P.length → ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4)) ∧
      (P.window.lastOffset+4=P.length →
        ContainsExact (if P.red_first then H else G) (2*P.window.anchors+3) ∨
        ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4)) := by
  obtain ⟨P,room,bound,span,fourTail⟩ := recruit_four_tail_closure six G H covers noGodd noHodd noGeven noHeven
  exact ⟨P,room,bound,span,fourTail,P.close_three_tail covers⟩

#check recruit_full_window_closure
end Erdos556External.AlternatingCycleWindow
