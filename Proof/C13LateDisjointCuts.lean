module
import all C13ColourAfterFourPentagons

/-! Christian Hissibini, private. A pair of disjoint strong cuts reduces
the support deficiency by four. Otherwise the strong cuts form a star
or are supported on three pentagons. -/
namespace Erdos556External.C13LateDisjointCuts
open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C13RimCutContacts (count symmetric)
open C13LateSupportLedger (reach delta)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem small_family {t : Nat} (hT : 4≤t)
    (E : Fin t→Fin t→Prop) [DecidableRel E]
    (symm : ∀ {i j},E i j→E j i) (loop : ∀ i,¬E i i)
    (intersect : ∀ {a b c d},E a b → E c d → a=c ∨ a=d ∨ b=c ∨ b=d) :
    let N (i : Fin t) := Finset.univ.filter (E i)
    (∑ i,(N i).card)≤2*(t-1) := by
  classical
  intro N
  have star (z : Fin t) (all : ∀ i j,E i j→i=z ∨ j=z) :
      (∑ i,(N i).card)≤2*(t-1) := by
    have small : (N z).card≤t-1 := by
      have sub : N z⊆Finset.univ.erase z := fun i hi=>Finset.mem_erase.mpr
        ⟨fun eq=>loop z (eq ▸ (Finset.mem_filter.mp hi).2),Finset.mem_univ i⟩
      have h := Finset.card_le_card sub
      simpa [Finset.card_erase_of_mem (Finset.mem_univ z)] using h
    have row (i : Fin t) (hi : i∈Finset.univ.erase z) : (N i).card≤1 := by
      apply Finset.card_le_one.mpr
      intro j hj k hk
      have edgeJ := (Finset.mem_filter.mp hj).2
      have edgeK := (Finset.mem_filter.mp hk).2
      have iz:=Finset.ne_of_mem_erase hi
      exact ((all i j edgeJ).resolve_left iz).trans ((all i k edgeK).resolve_left iz).symm
    have rest := Finset.sum_le_sum row
    rw [←Finset.sum_erase_add Finset.univ (fun i=>(N i).card) (Finset.mem_univ z)]
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ z),Finset.card_univ,Fintype.card_fin] at rest
    omega
  by_cases empty : ∀ i j,¬E i j
  · exact star ⟨0,by omega⟩ (fun i j h=>(empty i j h).elim)
  push Not at empty
  obtain ⟨a,b,ab⟩ := empty
  have neAB : a≠b := fun h=>loop b (h ▸ ab)
  by_cases allA : ∀ i j,E i j→i=a ∨ j=a
  · exact star a allA
  push Not at allA
  obtain ⟨i,j,edge,ia,ja⟩ := allA
  have meet : b=i ∨ b=j := by simpa [Ne.symm ia,Ne.symm ja] using intersect ab edge
  obtain ⟨c,bc,ca,cb⟩ : ∃ c,E b c ∧ c≠a ∧ c≠b := by
    rcases meet with eq|eq
    · subst i
      exact ⟨j,edge,ja,fun same=>loop b (same ▸ edge)⟩
    subst j
    exact ⟨i,symm edge,ia,fun same=>loop b (same ▸ edge)⟩
  have sides {i j : Fin t} (ij : E i j) (ib : i≠b) (jb : j≠b) :
      (i=a ∧ j=c) ∨ (i=c ∧ j=a) := by
    have ha : a=i ∨ a=j := by simpa [Ne.symm ib,Ne.symm jb] using intersect ab ij
    have hc : c=i ∨ c=j := by simpa [Ne.symm ib,Ne.symm jb] using intersect bc ij
    rcases ha with h|h <;> rcases hc with k|k
    · exact (ca (k.trans h.symm)).elim
    · exact Or.inl ⟨h.symm,k.symm⟩
    · exact Or.inr ⟨k.symm,h.symm⟩
    exact (ca (k.trans h.symm)).elim
  by_cases ac : E a c
  · let T : Finset (Fin t) := {a,b,c}
    have localEdge (i j : Fin t) (ij : E i j) : i∈T ∧ j∈T := by
      by_cases ib : i=b
      · subst i
        have hj := intersect ac ij
        have h : j=a ∨ j=c := by simpa [neAB,cb,eq_comm] using hj
        exact ⟨by simp [T],h.elim (fun k=>by simp [T,k]) (fun k=>by simp [T,k])⟩
      by_cases jb : j=b
      · subst j
        have hj := intersect ac (symm ij)
        have h : i=a ∨ i=c := by simpa [neAB,cb,eq_comm] using hj
        exact ⟨h.elim (fun k=>by simp [T,k]) (fun k=>by simp [T,k]),by simp [T]⟩
      rcases sides ij ib jb with ⟨hi,hj⟩|⟨hi,hj⟩ <;> simp [T,hi,hj]
    have size : T.card=3 := by
      simp [T,Finset.card_insert_of_notMem,neAB,Ne.symm ca,Ne.symm cb]
    have pay (i : Fin t) : (N i).card≤(if i∈T then 2 else 0) := by
      by_cases atT : i∈T
      · rw [ite_eq_left atT]
        have sub : N i⊆T.erase i := fun j hj=>
          have ij := (Finset.mem_filter.mp hj).2
          Finset.mem_erase.mpr ⟨fun eq=>loop i (eq ▸ ij),(localEdge i j ij).2⟩
        have bound := Finset.card_le_card sub
        rwa [Finset.card_erase_of_mem atT,size] at bound
      rw [ite_eq_right atT]
      have h : N i=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj=>atT (localEdge i j (Finset.mem_filter.mp hj).2).1
      rw [h]
      exact le_rfl
    have bill := Finset.sum_le_sum (s:=Finset.univ) fun i _=>pay i
    rw [←Finset.sum_filter] at bill
    have exact : (Finset.univ : Finset (Fin t)).filter (·∈T)=T := by ext i;simp
    rw [exact,Finset.sum_const,Nat.nsmul_eq_mul,size] at bill
    omega
  refine star b (fun i j ij=>?_ )
  by_contra! neither
  rcases sides ij neither.1 neither.2 with ⟨hi,hj⟩|⟨hi,hj⟩
  · exact ac (hi ▸ hj ▸ ij)
  exact ac (hj ▸ hi ▸ symm ij)

private theorem deficiency {n t : Nat} {G : Graph n} (P : Fin t→Rim G 5) (D : Finset (Fin t))
    (sigma : Fin t ↪ Fin t)
    (arcs : ∀ i∈D,i≠sigma i ∧ 2≤count (P i) (P (sigma i))) :
    delta P≤t-D.card := by
  classical
  apply Finset.sup_le
  intro S _
  have sub : (S∩D).map sigma⊆reach P S := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨hS,hD⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hS,arcs i hD⟩
  have image := Finset.card_le_card sub
  rw [Finset.card_map] at image
  have union := Finset.card_le_univ (S∪D)
  rw [Fintype.card_fin] at union
  have both := Finset.card_union_add_card_inter S D
  omega

theorem budgets {n t : Nat} (hT : 4≤t) (G : Graph n) (P : Fin t→Rim G 5)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : ∀ {i j : Fin t},i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices)) :
    let cuts := ∑ i : Fin t,∑ j∈Finset.univ.erase i,count (P i) (P j)
    cuts≤(t+18)*(t-1) ∨ (cuts≤C13PentagonTrianglePacking.general t ∧ delta P≤t-4) := by
  classical
  intro cuts
  let E (i j : Fin t) : Prop := i≠j ∧ 2≤count (P i) (P j)
  have symm {i j : Fin t} (h : E i j) : E j i :=
    ⟨h.1.symm,(symmetric (P j) (P i)).symm ▸ h.2⟩
  by_cases disjoint : ∃ a b c d,E a b ∧ E c d ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d
  · obtain ⟨a,b,c,d,ab,cd,ac,ad,bc,bd⟩ := disjoint
    refine Or.inr ⟨C13PentagonTrianglePacking.cuts G P short avoid @apart,?_⟩
    let D : Finset (Fin t) := {a,b,c,d}
    let sigma : Fin t ↪ Fin t := ((Equiv.swap a b).trans (Equiv.swap c d)).toEmbedding
    have atA : sigma a=b := by
      change Equiv.swap c d (Equiv.swap a b a)=b
      rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne bc bd]
    have atB : sigma b=a := by
      change Equiv.swap c d (Equiv.swap a b b)=a
      rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne ac ad]
    have atC : sigma c=d := by
      change Equiv.swap c d (Equiv.swap a b c)=d
      rw [Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm,Equiv.swap_apply_left]
    have atD : sigma d=c := by
      change Equiv.swap c d (Equiv.swap a b d)=c
      rw [Equiv.swap_apply_of_ne_of_ne ad.symm bd.symm,Equiv.swap_apply_right]
    have size : D.card=4 := by
      simp [D,Finset.card_insert_of_notMem,ab.1,cd.1,ac,ad,bc,bd]
    rw [←size]
    refine deficiency P D sigma ?_
    intro i hi
    rcases (show i=a ∨ i=b ∨ i=c ∨ i=d by simpa [D] using hi) with rfl|rfl|rfl|rfl
    · simpa only [atA] using ab
    · simpa only [atB] using symm ab
    · simpa only [atC] using cd
    simpa only [atD] using symm cd
  apply Or.inl
  have intersect {a b c d : Fin t} (ab : E a b) (cd : E c d) :
      a=c ∨ a=d ∨ b=c ∨ b=d := by
    by_contra! h
    exact disjoint ⟨a,b,c,d,ab,cd,h⟩
  let N (i : Fin t) := Finset.univ.filter (E i)
  have small := small_family hT E @symm (fun _ h=>h.1 rfl) @intersect
  change (∑ i,(N i).card)≤2*(t-1) at small
  have row (i : Fin t) :
      (∑ j∈Finset.univ.erase i,count (P i) (P j))≤(t-1)+9*(N i).card := by
    have cap (j : Fin t) (hj : j∈Finset.univ.erase i) : count (P i) (P j)≤1+(if E i j then 9 else 0) := by
      have ne := (Finset.ne_of_mem_erase hj).symm
      by_cases mark : E i j
      · rw [ite_eq_left mark,←C13RimCutContacts.cut,C13PartitionEdgeLedger.rim_cross]
        exact C13PentagonCutMatching.count_at_most_ten G (P i) (P j) short (apart ne)
      rw [ite_eq_right mark]
      exact Nat.le_of_lt_succ (by by_contra! high; exact mark ⟨ne,high⟩)
    have paid := Finset.sum_le_sum cap
    rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin] at paid
    have same : (Finset.univ.erase i).filter (E i)=N i := by
      ext j
      simp only [N,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,true_and]
      exact ⟨And.right,fun h=>⟨h.1.symm,h⟩⟩
    rw [same,Nat.mul_comm] at paid
    exact paid
  have sum := Finset.sum_le_sum (s:=Finset.univ) fun i _=>row i
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    ←Finset.mul_sum] at sum
  have bound := Nat.mul_le_mul_left 9 small
  change cuts≤t*(t-1)+9*(∑ i,(N i).card) at sum
  have regroup : (t+18)*(t-1)=t*(t-1)+9*(2*(t-1)) := by ring
  rw [regroup]
  omega

#print axioms budgets
end Erdos556External.C13LateDisjointCuts
