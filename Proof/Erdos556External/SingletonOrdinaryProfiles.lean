module
import all Erdos556External.SingletonAnchorForcing

/-! Private #556, Christian Hissibini. Actual faithful-profile consumers.
All ordinary profiles close through real maximal-cycle forcing and a
constructed blue cycle. Three explicit exceptional profiles remain.
Candidate, not admitted; this is not full KR4.4.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction ClosureContactProfiles
set_option autoImplicit false

def Prepared.ThreeExceptionalProfiles {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (u : Fin N) (z : Fin 4) : Prop :=
  (P.contactCode u=10 ∧ P.contactCode (P.window.outer 0)=7 ∧
    P.contactCode (P.window.outer (Fin.last P.window.anchors))=7) ∨
  (P.contactCode u=14 ∧ P.contactCode (P.window.outer 0)=5 ∧
    P.contactCode (P.window.outer (Fin.last P.window.anchors))=5) ∨
  (P.contactCode u=10 ∧ P.contactCode (P.window.outer 0)=13 ∧
    P.contactCode (P.window.outer (Fin.last P.window.anchors))=13 ∧ z.val=0)

theorem Prepared.close_or_three_exceptional_profiles {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+5≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (z : Fin 4)
    (first : P.commonTail u (P.window.outer 0) z)
    (last : P.commonTail u (P.window.outer (Fin.last P.window.anchors)) z)
    (unique : ∀ i : Fin 4,P.commonTail u (P.window.outer 0) i ∨
      P.commonTail u (P.window.outer (Fin.last P.window.anchors)) i → i=z)
    (profile : P.CollisionProfile u z) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) ∨
      P.ThreeExceptionalProfiles u z := by
  let B := if P.red_first then H else G
  have five : 5≤P.length := by omega
  have uNotFirst : u≠P.window.outer 0 := by simpa only [P.path.first] using avoid ⟨0,by omega⟩
  have uNotLast : u≠P.window.outer (Fin.last P.window.anchors) := by
    simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  have finish (edge : B.Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset))) :
      ContainsExact B (2*P.window.anchors+4) :=
    P.close_singleton_when_reserve_blue_last_anchor covers room u inside avoid z first last unique edge
  have triple1 (codeU : P.contactCode u=11) (v : Fin N) (vIn : v∈P.E) (different : u≠v)
      (codeV : P.contactCode v=5) : B.Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset)) :=
    P.blue_anchor_from_shifted_triple covers five u v inside vIn different 1 (Or.inl rfl)
      (P.red_at_tail_code covers v vIn 5 codeV (⟨0,by decide⟩ : Fin 4) (by decide))
      (P.red_at_tail_code covers v vIn 5 codeV (⟨2,by decide⟩ : Fin 4) (by decide))
      (P.red_at_tail_code covers u inside 11 codeU (⟨1,by decide⟩ : Fin 4) (by decide))
  have triple2 (codeU : P.contactCode u=13) (v : Fin N) (vIn : v∈P.E) (different : u≠v)
      (codeV : P.contactCode v=10) : B.Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset)) :=
    P.blue_anchor_from_shifted_triple covers five u v inside vIn different 2 (Or.inr rfl)
      (P.red_at_tail_code covers v vIn 10 codeV (⟨1,by decide⟩ : Fin 4) (by decide))
      (P.red_at_tail_code covers v vIn 10 codeV (⟨3,by decide⟩ : Fin 4) (by decide))
      (P.red_at_tail_code covers u inside 13 codeU (⟨2,by decide⟩ : Fin 4) (by decide))
  have detour2 (code : Nat) (codeU : P.contactCode u=code)
      (absent : codeBit code (⟨1,by decide⟩ : Fin 4)=false)
      (v : Fin N) (vIn : v∈P.E) (different : u≠v) (codeV : P.contactCode v=6) :
      B.Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset)) :=
    P.blue_anchor_from_shifted_detour covers u v inside vIn different 2 4 (by omega) (Or.inr rfl) (by omega)
      (P.red_at_tail_code covers u inside code codeU (⟨1,by decide⟩ : Fin 4) absent)
      (P.red_at_tail_code covers v vIn 6 codeV (⟨0,by decide⟩ : Fin 4) (by decide))
      (P.red_at_tail_code covers v vIn 6 codeV (⟨3,by decide⟩ : Fin 4) (by decide))
  have detour3 (codeU : P.contactCode u=13) (v : Fin N) (vIn : v∈P.E) (different : u≠v)
      (codeV : P.contactCode v=6) : B.Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset)) :=
    P.blue_anchor_from_shifted_detour covers u v inside vIn different 3 4 (by omega) (Or.inl rfl) (by omega)
      (P.red_at_tail_code covers u inside 13 codeU (⟨2,by decide⟩ : Fin 4) (by decide))
      (P.red_at_tail_code covers v vIn 6 codeV (⟨0,by decide⟩ : Fin 4) (by decide))
      (P.red_at_tail_code covers v vIn 6 codeV (⟨3,by decide⟩ : Fin 4) (by decide))
  unfold Prepared.CollisionProfile at profile
  rcases profile with p0 | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p12 | p13 | p14 | p15 | p16 | p17 | p18 | p19 | p20 | p21 | p22 | p23
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 5 p0.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 5 p1.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 5 p2.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 5 p3.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 5 p4.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 6 p5.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 6 p6.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 6 p7.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 6 p8.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 6 p9.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 6 p10.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 6 p11.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 6 p12.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 7 p13.1 (by decide)))
  · exact Or.inl (finish (detour2 10 p14.1 (by decide) _ (P.window.outer_mem 0) uNotFirst p14.2.1))
  · exact Or.inl (finish (detour2 10 p15.1 (by decide) _ (P.window.outer_mem 0) uNotFirst p15.2.1))
  · exact Or.inl (finish (detour2 10 p16.1 (by decide) _ (P.window.outer_mem (Fin.last P.window.anchors)) uNotLast p16.2.2.1))
  · exact Or.inr (Or.inl ⟨p17.1,p17.2.1,p17.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inr p18))
  · exact Or.inl (finish (triple1 p19.1 _ (P.window.outer_mem 0) uNotFirst p19.2.1))
  · exact Or.inl (finish (detour2 11 p20.1 (by decide) _ (P.window.outer_mem 0) uNotFirst p20.2.1))
  · exact Or.inl (finish (detour3 p21.1 _ (P.window.outer_mem 0) uNotFirst p21.2.1))
  · exact Or.inl (finish (triple2 p22.1 _ (P.window.outer_mem 0) uNotFirst p22.2.1))
  · exact Or.inr (Or.inr (Or.inl ⟨p23.1,p23.2.1,p23.2.2.1⟩))

#check Prepared.close_or_three_exceptional_profiles
end Erdos556External.AlternatingCycleWindow
