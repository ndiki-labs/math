module
import all Erdos556External.OddTwoColourStability

/-! Private #556, Christian Hissibini. Necessary upstream consumer for
r85 C11-STABLES and C13-NOYAU-9-11, corollary on independent sets.
An at-most-one omission is turned into exactly one ACTUAL vertex,
retaining all other host vertices and the actual clique/cut edges.
The three-colour exclusions of the resulting kernels remain OPEN.
-/
namespace Erdos556External.StableSetKernelCases
open Erdos556 DistinctRepresentatives OddTwoColourStability
set_option autoImplicit false

theorem exactly_one_omission {N m : Nat} (colour : EdgeColouring N) (c d : Fin 3)
    (host : List (Fin N)) (hostND : host.Nodup) (p : Partition m colour c d host) :
    ∃ (q : Fin N) (S T : List (Fin N)),(q::(S++T)).Nodup ∧
      (∀ x,x∈host ↔ x∈q::(S++T)) ∧ host.length=1+S.length+T.length ∧
      S.length≤2*m ∧ T.length≤2*m ∧
      (∀ x∈S,∀ y∈S,x≠y → colour x y=c) ∧
      (∀ x∈T,∀ y∈T,x≠y → colour x y=c) ∧
      (∀ x∈S,∀ y∈T,colour x y=d) := by
  classical
  have oneCover : ∃ q∈host,∀ x∈p.omitted,x=q := by
    cases h : p.omitted with
    | nil =>
      let q := p.left[0]'(by have h:=p.leftLower;omega)
      have qIn : q∈p.left := List.getElem_mem _
      refine ⟨q,(p.covers q).mpr (List.mem_append_left _ (List.mem_append_left _ qIn)),?_⟩
      intro x hx
      exact False.elim (List.not_mem_nil hx)
    | cons q rest =>
      have empty : rest=[] := by
        have few:=p.fewOmitted
        simp only [h,List.length_cons] at few
        cases rest with
        | nil => rfl
        | cons y ys => simp only [List.length_cons] at few;omega
      have single : p.omitted=[q] := by rw [h,empty]
      refine ⟨q,(p.covers q).mpr (List.mem_append_right _ (by rw [single];simp)),?_⟩
      intro x hx
      simpa only [empty,List.mem_singleton] using hx
  obtain ⟨q,qHost,omittedEqual⟩ := oneCover
  let S := available p.left [q]
  let T := available p.right [q]
  have sMem : ∀ x,x∈S ↔ x∈p.left ∧ x≠q := by
    intro x;simp [S,mem_available]
  have tMem : ∀ x,x∈T ↔ x∈p.right ∧ x≠q := by
    intro x;simp [T,mem_available]
  have keptND := (List.nodup_append.mp p.distinct).1
  have sND : S.Nodup := (List.nodup_append.mp keptND).1.filter _
  have tND : T.Nodup := (List.nodup_append.mp keptND).2.1.filter _
  have sIn : S⊆p.left := fun x hx => ((sMem x).mp hx).1
  have tIn : T⊆p.right := fun x hx => ((tMem x).mp hx).1
  have apart : ∀ x∈S,∀ y∈T,x≠y := fun x hx y hy =>
    (List.nodup_append.mp keptND).2.2 x (sIn hx) y (tIn hy)
  have qOutside : q∉S++T := by
    intro member
    rcases List.mem_append.mp member with hs|ht
    · exact ((sMem q).mp hs).2 rfl
    · exact ((tMem q).mp ht).2 rfl
  have allND : (q::(S++T)).Nodup := List.nodup_cons.mpr
    ⟨qOutside,List.nodup_append.mpr ⟨sND,tND,apart⟩⟩
  have cover : ∀ x,x∈host ↔ x∈q::(S++T) := by
    intro x
    constructor
    · intro hx
      by_cases same : x=q
      · exact List.mem_cons.mpr (Or.inl same)
      have inside := (p.covers x).mp hx
      rcases List.mem_append.mp inside with kept|removed
      · rcases List.mem_append.mp kept with hl|hr
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ ((sMem x).mpr ⟨hl,same⟩))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ ((tMem x).mpr ⟨hr,same⟩))
      · exact False.elim (same (omittedEqual x removed))
    · intro hx
      rcases List.mem_cons.mp hx with same|kept
      · exact same ▸ qHost
      · apply (p.covers x).mpr
        rcases List.mem_append.mp kept with hl|hr
        · exact List.mem_append_left _ (List.mem_append_left _ (sIn hl))
        · exact List.mem_append_left _ (List.mem_append_right _ (tIn hr))
  have lower := hostND.length_le_of_subset (fun x hx => (cover x).mp hx)
  have upper := allND.length_le_of_subset (fun x hx => (cover x).mpr hx)
  simp only [List.length_cons,List.length_append] at lower upper
  have sSize := sND.length_le_of_subset sIn
  have tSize := tND.length_le_of_subset tIn
  refine ⟨q,S,T,allND,cover,by omega,?_,?_,?_,?_,?_⟩
  · have h:=p.leftUpper;omega
  · have h:=p.rightUpper;omega
  · exact fun x hx y hy ne => p.leftClique x (sIn hx) y (sIn hy) ne
  · exact fun x hx y hy ne => p.rightClique x (tIn hx) y (tIn hy) ne
  · exact fun x hx y hy => p.cut x (sIn hx) y (tIn hy)

def Orders (m a b : Nat) : Prop :=
  (a=2*m-4 ∧ b=2*m) ∨ (a=2*m-3 ∧ b=2*m-1) ∨ (a=2*m-2 ∧ b=2*m-2)

private theorem three_cases_of_partition {N m : Nat} (six : 6≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c d : Fin 3)
    (host : List (Fin N)) (hostND : host.Nodup) (size : host.length=4*m-3)
    (p : Partition m colour c d host) :
    ∃ (q : Fin N) (S T : List (Fin N)),(q::(S++T)).Nodup ∧
      (∀ x,x∈host ↔ x∈q::(S++T)) ∧ Orders m S.length T.length ∧
      (∀ x∈S,∀ y∈S,x≠y → colour x y=c) ∧
      (∀ x∈T,∀ y∈T,x≠y → colour x y=c) ∧
      (∀ x∈S,∀ y∈T,colour x y=d) := by
  obtain ⟨q,S,T,nd,cover,total,sCap,tCap,sClique,tClique,cut⟩ := exactly_one_omission colour c d host hostND p
  by_cases ordered : S.length≤T.length
  · exact ⟨q,S,T,nd,cover,by unfold Orders;omega,sClique,tClique,cut⟩
  · have perm : (q::(S++T)).Perm (q::(T++S)) := List.perm_append_comm.cons q
    refine ⟨q,T,S,perm.nodup nd,?_,by unfold Orders;omega,tClique,sClique,?_⟩
    · intro x
      exact (cover x).trans perm.mem_iff
    · exact fun x hx y hy => (symmetric _ _).trans (cut y hy x hx)

theorem recruit_three_order_cases {N m : Nat} (six : 6≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c d : Fin 3) (different : c≠d)
    (host : List (Fin N)) (distinct : host.Nodup) (size : host.length=4*m-3)
    (palette : ∀ x∈host,∀ y∈host,x≠y → colour x y=c ∨ colour x y=d)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ (q : Fin N) (S T : List (Fin N)),(q::(S++T)).Nodup ∧
      (∀ x,x∈host ↔ x∈q::(S++T)) ∧ Orders m S.length T.length ∧
      (((∀ x∈S,∀ y∈S,x≠y → colour x y=c) ∧
        (∀ x∈T,∀ y∈T,x≠y → colour x y=c) ∧
        (∀ x∈S,∀ y∈T,colour x y=d)) ∨
       ((∀ x∈S,∀ y∈S,x≠y → colour x y=d) ∧
        (∀ x∈T,∀ y∈T,x≠y → colour x y=d) ∧
        (∀ x∈S,∀ y∈T,colour x y=c))) := by
  rcases OddTwoColourStability.recruit six colour symmetric c d different host distinct (by omega) palette cycleFree
    with first|second
  · obtain ⟨p⟩ := first
    obtain ⟨q,S,T,nd,cover,orders,sClique,tClique,cut⟩ :=
      three_cases_of_partition six colour symmetric c d host distinct size p
    exact ⟨q,S,T,nd,cover,orders,Or.inl ⟨sClique,tClique,cut⟩⟩
  · obtain ⟨p⟩ := second
    obtain ⟨q,S,T,nd,cover,orders,sClique,tClique,cut⟩ :=
      three_cases_of_partition six colour symmetric d c host distinct size p
    exact ⟨q,S,T,nd,cover,orders,Or.inr ⟨sClique,tClique,cut⟩⟩

#print axioms Erdos556External.StableSetKernelCases.exactly_one_omission
#check Erdos556External.StableSetKernelCases.recruit_three_order_cases
#print axioms Erdos556External.StableSetKernelCases.recruit_three_order_cases
end Erdos556External.StableSetKernelCases
