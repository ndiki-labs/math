module
import all Erdos556External.AlternatingCollisionEdges
import all Erdos556External.ClosureContactProfiles

/-! Private #556, Christian Hissibini. Necessary graph fidelity and
coverage consumer for the local singleton profiles. Real adjacency bits,
cover constraints derived from maximum, codes decoded by proved equations.
Candidate, not admitted; geometric profile consumers still OPEN.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction ClosureContactProfiles
set_option autoImplicit false

noncomputable def Prepared.blueContact {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (w : Fin N) (i : Fin 4) : Bool := by
  classical
  exact decide ((if P.red_first then H else G).Adj w (P.cycle (P.tailPosition i)))

noncomputable def Prepared.contactCode {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (w : Fin N) : Nat :=
  encode (P.blueContact w 0) (P.blueContact w 1) (P.blueContact w 2) (P.blueContact w 3)

theorem Prepared.blueContact_true {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (w : Fin N) (i : Fin 4) :
    P.blueContact w i=true ↔ (if P.red_first then H else G).Adj w (P.cycle (P.tailPosition i)) := by
  classical
  simp [Prepared.blueContact]

theorem Prepared.blueContact_code {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (w : Fin N) (i : Fin 4) :
    P.blueContact w i=codeBit (P.contactCode w) i :=
  (bit_eta (P.blueContact w) i).symm.trans (bit_eq_codeBit _ _ _ _ i)

theorem Prepared.cover_red_blue {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) :
    ∀ x y,x≠y → (if P.red_first then G else H).Adj x y ∨ (if P.red_first then H else G).Adj x y := by
  intro x y different
  rcases covers x y different with first | second
  · cases flag : P.red_first <;> simp [first]
  · cases flag : P.red_first <;> simp [second]

theorem Prepared.red_cycle_maximum {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    ¬(if P.red_first then G else H).HasCycleAtLeast (P.length+1) := by
  cases flag : P.red_first
  · simpa [flag] using P.max_second
  · simpa [flag] using P.max_first

theorem Prepared.contact_code_blue {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (w : Fin N) (code : Nat) (equal : P.contactCode w=code)
    (i : Fin 4) (present : codeBit code i=true) :
    (if P.red_first then H else G).Adj w (P.cycle (P.tailPosition i)) := by
  apply (P.blueContact_true w i).mp
  rw [P.blueContact_code,equal]
  exact present

theorem Prepared.contact_code_red {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (w : Fin N) (inside : w∈P.E) (code : Nat) (equal : P.contactCode w=code)
    (i : Fin 4) (absent : codeBit code i=false) :
    (if P.red_first then G else H).Adj w (P.cycle (P.tailPosition i)) := by
  rcases P.cover_red_blue covers w _ (P.outside w inside _) with red | blue
  · exact red
  · have value := (P.blueContact_true w i).mpr blue
    rw [P.blueContact_code,equal,absent] at value
    contradiction

theorem Prepared.contact_covers_path {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (w : Fin N) (inside : w∈P.E) :
    covers_path (P.blueContact w 0) (P.blueContact w 1) (P.blueContact w 2) (P.blueContact w 3) := by
  have pair (i : Fin 3) : (P.blueContact w i.castSucc || P.blueContact w i.succ)=true := by
    rcases P.cover_red_blue covers w _ (P.outside w inside (P.tailPosition i.castSucc)) with red | blue
    · have next := MaximalCycleClosingWindows.blue_next_to_red P.four
        (if P.red_first then G else H) (if P.red_first then H else G) (P.cover_red_blue covers)
        P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum (P.tailPosition i.castSucc) w
        (P.outside w inside) red
      have step : cycleStep (P.tailPosition i.castSucc) 1=P.tailPosition i.succ := by
        unfold Prepared.tailPosition
        rw [cycleStep_add]
        apply congrArg (cycleStep P.window.base)
        change P.window.lastOffset+1+i.val+1=P.window.lastOffset+1+(i.val+1)
        omega
      rw [step] at next
      have present := (P.blueContact_true w i.succ).mpr next
      simp only [present,Bool.or_true]
    · have present := (P.blueContact_true w i.castSucc).mpr blue
      simp only [present,Bool.true_or]
  exact ⟨pair 0,pair 1,pair 2⟩

theorem Prepared.commonTail_iff_bits {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (u v : Fin N) (i : Fin 4) :
    P.commonTail u v i ↔
      (bit (P.blueContact u 0) (P.blueContact u 1) (P.blueContact u 2) (P.blueContact u 3) i &&
       bit (P.blueContact v 0) (P.blueContact v 1) (P.blueContact v 2) (P.blueContact v 3) i)=true := by
  rw [bit_eta,bit_eta]
  constructor
  · intro edges
    exact Bool.and_eq_true_iff.mpr ⟨(P.blueContact_true u i).mpr edges.1,(P.blueContact_true v i).mpr edges.2⟩
  · intro value
    have edges := Bool.and_eq_true_iff.mp value
    exact ⟨(P.blueContact_true u i).mp edges.1,(P.blueContact_true v i).mp edges.2⟩

def Prepared.CollisionProfile {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (u : Fin N) (z : Fin 4) : Prop :=
    (P.contactCode u=5 ∧ P.contactCode (P.window.outer 0)=6 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=6 ∧ z.val=1) ∨
    (P.contactCode u=5 ∧ P.contactCode (P.window.outer 0)=6 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=14 ∧ z.val=1) ∨
    (P.contactCode u=5 ∧ P.contactCode (P.window.outer 0)=11 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=11 ∧ z.val=3) ∨
    (P.contactCode u=5 ∧ P.contactCode (P.window.outer 0)=14 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=6 ∧ z.val=1) ∨
    (P.contactCode u=5 ∧ P.contactCode (P.window.outer 0)=14 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=14 ∧ z.val=1) ∨
    (P.contactCode u=6 ∧ P.contactCode (P.window.outer 0)=5 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=5 ∧ z.val=1) ∨
    (P.contactCode u=6 ∧ P.contactCode (P.window.outer 0)=5 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=13 ∧ z.val=1) ∨
    (P.contactCode u=6 ∧ P.contactCode (P.window.outer 0)=10 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=10 ∧ z.val=2) ∨
    (P.contactCode u=6 ∧ P.contactCode (P.window.outer 0)=10 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=11 ∧ z.val=2) ∨
    (P.contactCode u=6 ∧ P.contactCode (P.window.outer 0)=11 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=10 ∧ z.val=2) ∨
    (P.contactCode u=6 ∧ P.contactCode (P.window.outer 0)=11 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=11 ∧ z.val=2) ∨
    (P.contactCode u=6 ∧ P.contactCode (P.window.outer 0)=13 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=5 ∧ z.val=1) ∨
    (P.contactCode u=6 ∧ P.contactCode (P.window.outer 0)=13 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=13 ∧ z.val=1) ∨
    (P.contactCode u=7 ∧ P.contactCode (P.window.outer 0)=10 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=10 ∧ z.val=2) ∨
    (P.contactCode u=10 ∧ P.contactCode (P.window.outer 0)=6 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=6 ∧ z.val=2) ∨
    (P.contactCode u=10 ∧ P.contactCode (P.window.outer 0)=6 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=7 ∧ z.val=2) ∨
    (P.contactCode u=10 ∧ P.contactCode (P.window.outer 0)=7 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=6 ∧ z.val=2) ∨
    (P.contactCode u=10 ∧ P.contactCode (P.window.outer 0)=7 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=7 ∧ z.val=2) ∨
    (P.contactCode u=10 ∧ P.contactCode (P.window.outer 0)=13 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=13 ∧ z.val=0) ∨
    (P.contactCode u=11 ∧ P.contactCode (P.window.outer 0)=5 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=5 ∧ z.val=3) ∨
    (P.contactCode u=11 ∧ P.contactCode (P.window.outer 0)=6 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=6 ∧ z.val=2) ∨
    (P.contactCode u=13 ∧ P.contactCode (P.window.outer 0)=6 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=6 ∧ z.val=1) ∨
    (P.contactCode u=13 ∧ P.contactCode (P.window.outer 0)=10 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=10 ∧ z.val=0) ∨
    (P.contactCode u=14 ∧ P.contactCode (P.window.outer 0)=5 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=5 ∧ z.val=1)

theorem Prepared.singleton_contact_profiles {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u : Fin N) (inside : u∈P.E) (z : Fin 4)
    (first : P.commonTail u (P.window.outer 0) z)
    (last : P.commonTail u (P.window.outer (Fin.last P.window.anchors)) z)
    (unique : ∀ i : Fin 4,P.commonTail u (P.window.outer 0) i ∨
      P.commonTail u (P.window.outer (Fin.last P.window.anchors)) i → i=z) :
    P.CollisionProfile u z := by
  apply singleton_profiles_exhaustive
    (P.blueContact u 0) (P.blueContact u 1) (P.blueContact u 2) (P.blueContact u 3)
    (P.blueContact (P.window.outer 0) 0) (P.blueContact (P.window.outer 0) 1)
    (P.blueContact (P.window.outer 0) 2) (P.blueContact (P.window.outer 0) 3)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 0)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 1)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 2)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 3) z
    (P.contact_covers_path covers u inside)
    (P.contact_covers_path covers _ (P.window.outer_mem 0))
    (P.contact_covers_path covers _ (P.window.outer_mem _))
    ((P.commonTail_iff_bits _ _ _).mp first) ((P.commonTail_iff_bits _ _ _).mp last)
  intro i either
  apply unique i
  rcases either with left | right
  · exact Or.inl ((P.commonTail_iff_bits _ _ _).mpr left)
  · exact Or.inr ((P.commonTail_iff_bits _ _ _).mpr right)

theorem recruit_closure_or_faithful_profile {m : Nat} (six : 6≤m) (G H : Graph (3*m+1))
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noGodd : ¬ContainsExact G (2*m+1)) (noHodd : ¬ContainsExact H (2*m+1))
    (noGeven : ¬ContainsExact G (2*m+2)) (noHeven : ¬ContainsExact H (2*m+2)) :
    ∃ P : Prepared G H m,
      (P.window.anchors+1<m → P.length≤P.window.lastOffset+6 ∧
        (P.length=P.window.lastOffset+6 →
          ∃ k,P.path.vertex k=P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)))) ∧
      (P.window.lastOffset+5≤P.length → ∃ u∈P.E,(∀ k,u≠P.path.vertex k) ∧
        (ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) ∨
          (if P.red_first then H else G).Adj u (P.window.outer 0) ∧
          (if P.red_first then H else G).Adj u (P.window.outer (Fin.last P.window.anchors)) ∧
          ∃ z : Fin 4,P.commonTail u (P.window.outer 0) z ∧
            P.commonTail u (P.window.outer (Fin.last P.window.anchors)) z ∧
            (∀ j : Fin 4,P.commonTail u (P.window.outer 0) j ∨
              P.commonTail u (P.window.outer (Fin.last P.window.anchors)) j → j=z) ∧
            P.CollisionProfile u z)) := by
  obtain ⟨P,span,closing⟩ := recruit_closure_or_blue_reserve_edges_collision six G H covers noGodd noHodd noGeven noHeven
  refine ⟨P,span,?_⟩
  intro room
  obtain ⟨u,inside,avoid,either⟩ := closing room
  refine ⟨u,inside,avoid,?_⟩
  rcases either with cycle | ⟨firstEdge,lastEdge,z,first,last,unique⟩
  · exact Or.inl cycle
  · exact Or.inr ⟨firstEdge,lastEdge,z,first,last,unique,
      P.singleton_contact_profiles covers u inside z first last unique⟩

#check recruit_closure_or_faithful_profile
#print axioms recruit_closure_or_faithful_profile
end Erdos556External.AlternatingCycleWindow
