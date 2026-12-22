module
import all C7OuterSeparate
namespace Erdos556External.C7OuterTwelve
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion C7CoreExpand C7CoreSecond C7OuterGrid C7OuterCross C7OuterSeparate
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 26000
open scoped Classical

variable {m : Nat} {G : Graph m} {A B : Finset (Fin m)} {x y w : Fin m}
theorem reduce (s : Shore G A B) (six : 6≤cutoff m) (x y : Fin m) {b : Fin m} (hb : b∈B) :
    4≤(contacts G A b \ {x,y}).card := by
  have inc : contacts G A b ⊆ (contacts G A b \ {x,y}) ∪ {x,y} := by
    intro a ha
    by_cases j : a∈({x,y} : Finset (Fin m))
    · exact Finset.mem_union.mpr (Or.inr j)
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨ha,j⟩))
  have cap := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
  rw [degree_contacts (C7CoreSides.flip s) hb] at cap
  have := s.high b
  have := card_pair x y
  omega

theorem crossing {b c : Fin m} (hb : b∈contacts G B x) (hc : c∈contacts G B y)
    (bw : b≠w) (cw : c≠w) (bc : b≠c) (none : ¬Long G A B x y w) :
    Disjoint (contacts G A b \ {x,y}) (contacts G A c \ {x,y}) := by
  apply Finset.disjoint_left.mpr
  intro a ha h
  obtain ⟨l,ne⟩ := Finset.mem_sdiff.mp ha
  exact ne (witness hb hc bw cw bc none (Finset.mem_inter.mpr ⟨l,(Finset.mem_sdiff.mp h).1⟩))

theorem twelve (s : Shore G A B) (eq : A.card=12) (cap : B.card≤12) (hx : x∈A) (hy : y∈A)
    (w : Fin m) : Long G A B x y w := by
  have sz := sizes s
  have gt : 14≤m := by
    have := s.size
    have bound := s.total
    have cost := bill s
    by_contra! few
    have opt : m=12 ∨ m=13 := by omega
    rcases opt with h|h
    · have e : B.card=0 := by omega
      rw [e,Nat.mul_zero] at cost
      rw [show target m=33 by rw [h];decide] at bound
      omega
    have e : B.card=1 := by omega
    rw [e,Nat.mul_one] at cost
    rw [show target m=37 by rw [h];decide] at bound
    omega
  have six : 6≤cutoff m := by unfold cutoff;split_ifs <;> omega
  have enough : B.card+2≤2*cutoff m := by unfold cutoff;split_ifs <;> omega
  let U := contacts G B x
  let V := contacts G B y
  have xu : cutoff m≤U.card := by unfold U;rw [degree_contacts s hx];exact s.high _
  have yv : cutoff m≤V.card := by unfold V;rw [degree_contacts s hy];exact s.high _
  have overlap : 2≤(U ∩ V).card := by
    have sub : U ∪ V ⊆ B := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have := Finset.card_le_card sub
    have := Finset.card_union_add_card_inter U V
    omega
  obtain ⟨b,hb,bw⟩ := fresh (U:=U ∩ V) (D:={w}) (by rw [Finset.card_singleton];omega)
  have nb : b≠w := fun e=>bw (Finset.mem_singleton.mpr e)
  obtain ⟨c,hc,dc⟩ := fresh (U:=U) (D:={w,b}) (by have:=card_pair w b;omega)
  obtain ⟨d,hd,dd⟩ := fresh (U:=V) (D:={w,b,c}) (by
    have := card_pair b c
    have := Finset.card_insert_le w ({b,c} : Finset (Fin m))
    omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at dc dd
  obtain ⟨lb,rb⟩ := Finset.mem_inter.mp hb
  by_contra none
  let L (i : Fin m) := contacts G A i \ {x,y}
  have bc : Disjoint (L c) (L b) := crossing hc rb dc.1 nb dc.2 none
  have bd : Disjoint (L b) (L d) := crossing lb hd nb dd.1 (fun e=>dd.2.1 e.symm) none
  have cd : Disjoint (L c) (L d) := crossing hc hd dc.1 dd.1 (fun e=>dd.2.2 e.symm) none
  have each (i : Fin m) : L i ⊆ A.erase x := by
    intro a ha
    obtain ⟨mem,diff⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_erase.mpr ⟨fun e=>diff (Finset.mem_insert.mpr (Or.inl e)),(member.mp mem).1⟩
  have whole := Finset.card_le_card (Finset.union_subset (Finset.union_subset (each c) (each b)) (each d))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨cd,bd⟩),
    Finset.card_union_of_disjoint bc,Finset.card_erase_of_mem hx] at whole
  have h₁ : 4≤(L b).card := reduce s six x y (member.mp lb).1
  have h₂ : 4≤(L c).card := reduce s six x y (member.mp hc).1
  have h₃ : 4≤(L d).card := reduce s six x y (member.mp hd).1
  omega
#print axioms twelve
end Erdos556External.C7OuterTwelve
