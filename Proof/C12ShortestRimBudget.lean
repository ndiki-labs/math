module
import all C12ShortestRimContacts
import all C12RimCounting
import all RamseyC12.PrivateBudget
import all RamseyC12.Cuts

/-! Christian Hissibini, private. Count the two sides and the actual
crossing edges of a shortest long rim in a minimal graph. -/
namespace Erdos556External.C12ShortestRimBudget

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C12ShortestRimContacts
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem list_bound {α : Type} (xs : List α) (f : α→Nat) (q : Nat)
    (localBound : ∀ x∈xs,f x≤q) : (xs.map f).sum≤xs.length*q := by
  have upper := sum_map_le xs f (fun _=>q) localBound
  have sumConst (ys : List α) : (ys.map (fun _=>q)).sum=ys.length*q := by
    induction ys with
    | nil => simp
    | cons x ys ih => simp [Nat.add_mul,Nat.add_comm]
  rwa [sumConst] at upper

private theorem list_lower {α : Type} (xs : List α) (f : α→Nat) (q : Nat)
    (localBound : ∀ x∈xs,q≤f x) : xs.length*q≤(xs.map f).sum := by
  have lower := sum_map_le xs (fun _=>q) f localBound
  have sumConst (ys : List α) : (ys.map (fun _=>q)).sum=ys.length*q := by
    induction ys with
    | nil => simp
    | cons x ys ih => simp [Nat.add_mul,Nat.add_comm]
  rwa [sumConst] at lower

theorem estimate {n k : Nat} (G : Graph n) (r : Rim G k) (positive : 0<k)
    (minimal : MinimalAbove ceiling G) (large : 23≤n)
    (colCap : Nat)
    (cols : ∀ x,outside r x → (touches r x).card≤colCap) :
    let Q := G.induced r.vertices r.vertices.injective
    k*(step n+1)≤2*Q.edgeCount+(n-k)*colCap ∧
    G.edgeCount≤Q.edgeCount+ceiling (n-k)+(n-k)*colCap := by
  classical
  let C := (List.finRange k).map r.vertices
  let U := (List.finRange n).filter (fun x=>decide (outside r x))
  have fresh (x : Fin n) (mem : x∈U) : outside r x :=
    of_decide_eq_true (List.mem_filter.mp mem).2
  have cut (x : Fin n) : x∈C ∨ x∈U := by
    by_cases was : ∃ i,r.vertices i=x
    · obtain ⟨i,atX⟩ := was
      exact Or.inl (List.mem_map.mpr ⟨i,List.mem_finRange _,atX⟩)
    have isOut : outside r x := fun i equal=>was ⟨i,equal⟩
    exact Or.inr (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true isOut⟩)
  have apart (x : Fin n) (inU : x∈U) (y : Fin n) (inC : y∈C) : x≠y := by
    intro same
    obtain ⟨i,_,rAt⟩ := List.mem_map.mp inC
    exact fresh x inU i (rAt.trans same.symm)
  have Uonce : U.Nodup := (List.nodup_finRange n).filter _
  have Conce : C.Nodup := (List.nodup_finRange k).map r.vertices.injective
  have cover : (U++C).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨Uonce,Conce,apart⟩)
      (List.nodup_finRange n)).mpr
    intro x
    exact ⟨fun _=>List.mem_finRange _,fun _=>List.mem_append.mpr (cut x).symm⟩
  have reversed : (C++U).Perm (List.finRange n) :=
    (List.perm_append_comm : (C++U).Perm (U++C)).trans cover
  have lengthC : C.length=k := by simp [C]
  have lengthU : U.length=n-k := by
    have summed := cover.length_eq
    simp only [List.length_append,List.length_finRange,lengthC] at summed
    omega
  have kRoom : k≤n := by
    have h := cover.length_eq
    simp only [List.length_append,List.length_finRange,lengthC] at h
    omega
  have partitionEdge := (G.edgeCountIn_perm cover).symm
  rw [Graph.edgeCountIn_finRange,G.edgeCountIn_append] at partitionEdge
  have other := (G.edgeCountIn_perm reversed).symm
  rw [Graph.edgeCountIn_finRange,G.edgeCountIn_append] at other
  have sameCut : G.cutCount C U=G.cutCount U C := by omega
  have colSum : G.cutCount U C≤(n-k)*colCap := by
    have budget := list_bound U (G.degreeIn C) colCap (by
      intro x hx
      rw [C12RimCounting.attachment_count G r x]
      exact cols x (fresh x hx))
    simpa only [Graph.cutCount,lengthU] using budget
  have doubled := G.weighted_degree_sum C (fun _=>1)
  have scale := pairSum_mul C 2 (fun u v=>if G.adj u v then 1 else 0)
  have agree : (fun u v => if G.adj u v then (1:Nat)+1 else 0)=
      (fun u v=>2*(if G.adj u v then 1 else 0)) := by
    funext u v
    cases G.adj u v <;> decide
  change pairSum C (fun u v=>if G.adj u v then (1:Nat)+1 else 0)=
    (C.map (fun u=>1*G.degreeIn C u)).sum at doubled
  rw [agree,scale] at doubled
  have pairCount := G.edgeCountIn_pairSum C
  rw [←pairCount] at doubled
  simp only [Nat.one_mul] at doubled
  have exactDouble : 2*G.edgeCountIn C=(C.map (G.degreeIn C)).sum := doubled
  have exterior := minimal_list_bound G minimal U Uonce (by rw [lengthU];omega)
  rw [lengthU] at exterior
  have minimum := list_lower C G.degree (step n+1) (fun x _=>minimal_degree_floor G minimal large x)
  rw [lengthC] at minimum
  have fold (x : Fin n) : G.degree x=G.degreeIn C x+G.degreeIn U x := by
    have agree := reversed.countP_eq (G.adj x)
    change G.degreeIn (C++U) x=G.degree x at agree
    rw [Graph.degreeIn_append] at agree
    exact agree.symm
  have degrees : (C.map G.degree).sum=(C.map (G.degreeIn C)).sum+G.cutCount C U := by
    unfold Graph.cutCount
    rw [List.map_congr_left (f:=G.degree)
      (g:=fun x=>G.degreeIn C x+G.degreeIn U x) (fun x _=>fold x),sum_map_add]
  have rimCount := G.edgeCountIn_induced r.vertices r.vertices.injective (List.finRange k)
  rw [Graph.edgeCountIn_finRange] at rimCount
  change (G.induced r.vertices r.vertices.injective).edgeCount=G.edgeCountIn C at rimCount
  dsimp only []
  rw [rimCount]
  constructor
  · omega
  rw [partitionEdge]
  exact Nat.add_le_add ((Nat.add_le_add exterior (Nat.le_refl _)).trans_eq (Nat.add_comm _ _)) colSum

theorem cap_of_rows {n k : Nat} (G : Graph n) (r : Rim G k) (rowCap : Nat)
    (rows : ∀ i,(touches r (r.vertices i)).card≤rowCap) :
    2*(G.induced r.vertices r.vertices.injective).edgeCount≤k*rowCap := by
  let C := (List.finRange k).map r.vertices
  have rowSum : (C.map (G.degreeIn C)).sum ≤ k*rowCap := by
    have budget := list_bound C (G.degreeIn C) rowCap (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      rw [C12RimCounting.attachment_count G r _]
      exact rows i)
    simpa [C] using budget
  have doubled := G.weighted_degree_sum C (fun _=>1)
  have scale := pairSum_mul C 2 (fun u v=>if G.adj u v then 1 else 0)
  have agree : (fun u v => if G.adj u v then (1:Nat)+1 else 0)=
      (fun u v=>2*(if G.adj u v then 1 else 0)) := by
    funext u v
    cases G.adj u v <;> decide
  change pairSum C (fun u v=>if G.adj u v then (1:Nat)+1 else 0)=
    (C.map (fun u=>1*G.degreeIn C u)).sum at doubled
  rw [agree,scale,←G.edgeCountIn_pairSum] at doubled
  simp only [Nat.one_mul] at doubled
  have rimCount := G.edgeCountIn_induced r.vertices r.vertices.injective (List.finRange k)
  rw [Graph.edgeCountIn_finRange] at rimCount
  change (G.induced r.vertices r.vertices.injective).edgeCount=G.edgeCountIn C at rimCount
  rw [rimCount,doubled]
  exact rowSum

private theorem table : ∀ n k : Fin 36,23≤n.val → 16≤k.val → k.val≤n.val →
    (k.val*rimCap k.val+(n.val-k.val)*spokeCap k.val < k.val*(step n.val+1)) ∨
    ((k.val*rimCap k.val)/2+ceiling (n.val-k.val)+(n.val-k.val)*spokeCap k.val≤ceiling n.val) := by
  decide +kernel

theorem excludes {n k : Nat} (G : Graph n) (r : Rim G k) (large : 23≤n) (small : n≤35)
    (rimLarge : 16≤k) (minimal : MinimalAbove ceiling G)
    (missing : ∀ j,12≤j → j<k → ¬G.ContainsCycle j) : False := by
  have fits : k≤n := by simpa using Fintype.card_le_of_injective r.vertices r.vertices.injective
  have upper := estimate G r (by omega) minimal large (spokeCap k)
    (spoke_row G r (by omega) (by omega) missing)
  have cap := cap_of_rows G r (rimCap k) (chord_row G r rimLarge (by omega) missing)
  dsimp only [] at upper
  have estimated := table ⟨n,by omega⟩ ⟨k,by omega⟩ large rimLarge fits
  change (k*rimCap k+(n-k)*spokeCap k<k*(step n+1)) ∨
    ((k*rimCap k)/2+ceiling (n-k)+(n-k)*spokeCap k≤ceiling n) at estimated
  obtain violatesDegree | violatesEdges := estimated
  · have level := upper.1
    omega
  have dense := minimal.1
  have level := upper.2
  omega

set_option pp.fullNames true in
#check @excludes
#print axioms excludes

end Erdos556External.C12ShortestRimBudget
