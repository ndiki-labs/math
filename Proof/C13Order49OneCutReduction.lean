module
import all C13Order49SingleCutWindows
import all C13LateTwoWindowLedger
import all C13Order48TwoConnectedRims

/-! Christian Hissibini, private. Eliminate actual order-49 pairs with
one cut edge and a bipartite remainder with 241 to 260 edges. -/
namespace Erdos556External.C13Order49OneCutReduction

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13TerminalChain
open C13RimCutContacts (count)
open C13BipartiteDefects (side)
open C13Order47AttachmentSums (charge cap complement)
open C13Order49AnchorWindows (contacts contact_iff)
open C13Order49SingleCutWindows (core oneEdge path_cap)
open C12SpokeNormalization (idx idx_bijection shifted)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem shift_range {n : Nat} {G : Graph n} (P : Rim G 5) (a : Fin 5) :
    Set.range (shifted P a).vertices=Set.range P.vertices := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨idx a u,rfl⟩
  rintro ⟨u,rfl⟩
  obtain ⟨v,h⟩ := (idx_bijection a).2 u
  exact ⟨v,congrArg P.vertices h⟩

private theorem shift_contacts {n : Nat} {G : Graph n} (P : Rim G 5) (a : Fin 5) (x : Fin n) :
    (touches (shifted P a) x).card=(touches P x).card := by
  classical
  let e : Fin 5 ↪ Fin 5 := ⟨idx a,(idx_bijection a).1⟩
  have eq : (touches (shifted P a) x).map e=touches P x := by
    ext j
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      exact (touches_iff P x _).mpr ((touches_iff (shifted P a) x _).mp hi)
    intro h
    obtain ⟨i,hi⟩ := (idx_bijection a).2 j
    refine Finset.mem_map.mpr ⟨i,?_,hi⟩
    apply (touches_iff (shifted P a) x _).mpr
    change (relation G).Adj (P.vertices (idx a i)) x
    rw [hi]
    exact (touches_iff P x _).mp h
  rw [←eq,Finset.card_map]

private def motifFn {n : Nat} {G : Graph n} (R S : Rim G 5) (i : Fin 10) : Fin n :=
  Fin.addCases (m:=5) (n:=5) (motive:=fun _=>Fin n) (fun a=>R.vertices a) (fun a=>S.vertices a) i

private theorem fn_left {n : Nat} {G : Graph n} (R S : Rim G 5) (a : Fin 5) :
    motifFn R S (a.castAdd 5)=R.vertices a :=
  Fin.addCases_left (m:=5) (n:=5) (motive:=fun _=>Fin n) (left:=fun a=>R.vertices a) (right:=fun a=>S.vertices a) a

private theorem fn_right {n : Nat} {G : Graph n} (R S : Rim G 5) (a : Fin 5) :
    motifFn R S (Fin.natAdd 5 a)=S.vertices a :=
  Fin.addCases_right (m:=5) (n:=5) (motive:=fun _=>Fin n) (left:=fun a=>R.vertices a) (right:=fun a=>S.vertices a) a

private theorem addresses (i : Fin 10) : (∃ a : Fin 5,a.castAdd 5=i) ∨ (∃ b : Fin 5,Fin.natAdd 5 b=i) :=
  (by decide +kernel : ∀ j : Fin 10,(∃ a : Fin 5,a.castAdd 5=j) ∨ (∃ b : Fin 5,Fin.natAdd 5 b=j)) i

private def motif {n : Nat} {G : Graph n} (R S : Rim G 5)
    (apart : Disjoint (Set.range R.vertices) (Set.range S.vertices)) : Fin 10 ↪ Fin n :=
  ⟨motifFn R S,by
    intro i j same
    rcases addresses i with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases addresses j with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact congrArg (Fin.castAdd 5) (R.vertices.injective (by simpa only [fn_left,fn_right] using same))
    · have hit : R.vertices x=S.vertices y := by simpa only [fn_left,fn_right] using same
      exact (Set.disjoint_left.mp apart ⟨_,rfl⟩ ⟨_,hit.symm⟩).elim
    · have hit : S.vertices x=R.vertices y := by simpa only [fn_left,fn_right] using same
      exact (Set.disjoint_left.mp apart ⟨_,hit.symm⟩ ⟨_,rfl⟩).elim
    · exact congrArg (Fin.natAdd 5) (S.vertices.injective (by simpa only [fn_left,fn_right] using same))⟩

private theorem motif_left {n : Nat} {G : Graph n} (R S : Rim G 5)
    (h : Disjoint (Set.range R.vertices) (Set.range S.vertices)) (a : Fin 5) :
    motif R S h (a.castAdd 5)=R.vertices a := fn_left R S a

private theorem motif_right {n : Nat} {G : Graph n} (R S : Rim G 5)
    (h : Disjoint (Set.range R.vertices) (Set.range S.vertices)) (a : Fin 5) :
    motif R S h (Fin.natAdd 5 a)=S.vertices a := fn_right R S a

private theorem image_motif {n : Nat} {G : Graph n} (R S : Rim G 5)
    (apart : Disjoint (Set.range R.vertices) (Set.range S.vertices)) :
    Set.range (motif R S apart)=Set.range R.vertices∪Set.range S.vertices := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    rcases addresses j with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact Or.inl ⟨a,(motif_left R S apart a).symm⟩
    · exact Or.inr ⟨b,(motif_right R S apart b).symm⟩
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact ⟨j.castAdd 5,motif_left R S apart j⟩
  exact ⟨Fin.natAdd 5 j,motif_right R S apart j⟩

private theorem sum_addresses (f : Fin 10→Nat) :
    (∑ i,f i)=(∑ i : Fin 5,f (i.castAdd 5))+(∑ i : Fin 5,f (Fin.natAdd 5 i)) := by
  let A : Fin 5 ↪ Fin 10 := ⟨Fin.castAdd 5,fun i j eq=>Fin.ext (congrArg (fun t : Fin 10=>t.val) eq)⟩
  let B : Fin 5 ↪ Fin 10 := ⟨Fin.natAdd 5,fun i j eq=>Fin.ext (by
    have h := congrArg (fun t : Fin 10=>t.val) eq
    change 5+i.val=5+j.val at h
    omega)⟩
  let L := Finset.univ.map A
  let R := Finset.univ.map B
  have cover : L∪R=Finset.univ := by decide +kernel
  have apart : Disjoint L R := by decide +kernel
  rw [←cover,Finset.sum_union apart]
  simp only [L,R,Finset.sum_map]
  rfl

private theorem motif_edges {n : Nat} (G : Graph n) (R S : Rim G 5)
    (apart : Disjoint (Set.range R.vertices) (Set.range S.vertices))
    (bridge : (relation G).Adj (R.vertices 0) (S.vertices 0)) :
    ∀ {i j},core.Adj i j→(relation G).Adj (motif R S apart i) (motif R S apart j) := by
  have left : ∀ a b : Fin 5,oneEdge (a.castAdd 5) (b.castAdd 5)=true →
      b=Erdos556.next a ∨ a=Erdos556.next b := by decide +kernel
  have right : ∀ a b : Fin 5,oneEdge (Fin.natAdd 5 a) (Fin.natAdd 5 b)=true →
      b=Erdos556.next a ∨ a=Erdos556.next b := by decide +kernel
  have cross : ∀ a b : Fin 5,oneEdge (a.castAdd 5) (Fin.natAdd 5 b)=true →
      a=0 ∧ b=0 := by decide +kernel
  intro i j edge
  rcases addresses i with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases addresses j with ⟨b,rfl⟩|⟨b,rfl⟩
  · simp only [motif_left]
    rcases left a b edge with move|move
    · rw [move]; exact R.follows _ _ rfl
    rw [move]; exact (relation G).symmetric (R.follows _ _ rfl)
  · simp only [motif_left,motif_right]
    obtain ⟨rfl,rfl⟩ := cross a b edge
    exact bridge
  · simp only [motif_left,motif_right]
    obtain ⟨rfl,rfl⟩ := cross b a (core.symmetric edge)
    exact (relation G).symmetric bridge
  simp only [motif_right]
  rcases right a b edge with move|move
  · rw [move]; exact S.follows _ _ rfl
  rw [move]; exact (relation G).symmetric (S.follows _ _ rfl)

private theorem motif_charge {n m : Nat} (G : Graph n) (R S : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range R.vertices) (Set.range S.vertices)) (x : Fin m) :
    (contacts G (motif R S apart) (F x)).card=charge R F x+charge S F x := by
  classical
  unfold contacts charge
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,sum_addresses]
  have count (P : Rim G 5) : (touches P (F x)).card=
      ∑ i : Fin 5,if (relation G).Adj (F x) (P.vertices i) then 1 else 0 := by
    have eq : touches P (F x)=Finset.univ.filter (fun i=>(relation G).Adj (F x) (P.vertices i)) := by
      ext i
      simp only [touches_iff,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨(relation G).symmetric,(relation G).symmetric⟩
    rw [eq,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [count R,count S]
  simp only [motif_left,motif_right]

private noncomputable local instance {i : Type} [Fintype i] : Fintype (Option i) :=
  C13PentagonPartitionBudget.optionFintype

theorem excludes {m : Nat} (G : Graph 49) (F : Fin m ↪ Fin 49) (chain : Chain G m F [5,5])
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool) (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (left : (side part c).card=19) (right : (side part (!c)).card=20) (dense : 392≤G.edgeCount)
    (P : Fin 2→Rim G 5)
    (apart : ∀ {i j : Fin 2},i≠j→Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range F))
    (cover : (Finset.univ : Finset (Option (Fin 2))).biUnion (C13PentagonPartitionBudget.block P F)=Finset.univ)
    (one : count (P 0) (P 1)=1)
    (lower : 241≤(G.induced F F.injective).edgeCount) (upper : (G.induced F F.injective).edgeCount≤260) : False := by
  classical
  let R := P 0
  let S := P 1
  have separated : Disjoint (Set.range R.vertices) (Set.range S.vertices) := apart (by decide)
  have cut : count R S=1 := one
  obtain ⟨a,b,edge⟩ := C13Order48TwoConnectedRims.aBridge G R S (by rw [cut];decide)
  let R' := shifted R a
  let S' := shifted S b
  have rangeR : Set.range R'.vertices=Set.range R.vertices := shift_range R a
  have rangeS : Set.range S'.vertices=Set.range S.vertices := shift_range S b
  have pq : Disjoint (Set.range R'.vertices) (Set.range S'.vertices) := by rwa [rangeR,rangeS]
  have bridge : (relation G).Adj (R'.vertices 0) (S'.vertices 0) := by
    have zero : ∀ i : Fin 5,idx i 0=i := by decide +kernel
    change (relation G).Adj (R.vertices (idx a 0)) (S.vertices (idx b 0))
    simpa only [zero] using edge
  let A := motif R' S' pq
  have cleanCore : Disjoint (Set.range A) (Set.range F) := by
    rw [image_motif,rangeR,rangeS,Set.disjoint_union_left]
    exact ⟨clean 0,clean 1⟩
  let H := G.induced F F.injective
  have mSize : m=39 := by
    have h := C13TerminalCharges.Chain.size chain
    change 49=m+10 at h
    omega
  have sorted : (side part c).card≤(side part (!c)).card := by omega
  have edgeFloor : BipartiteComponentBudget.bound (12 : ℚ) ((side part c).card : ℚ)
      ((side part (!c)).card : ℚ)<H.edgeCount := by
    rw [left,right]
    change BipartiteComponentBudget.bound (12 : ℚ) (19 : ℚ) (20 : ℚ)<(H.edgeCount : ℚ)
    rw [show BipartiteComponentBudget.bound (12 : ℚ) (19 : ℚ) (20 : ℚ)=240 by decide +kernel]
    exact_mod_cast (show 240<H.edgeCount from lower)
  obtain ⟨W⟩ := C13LateTerminalPath.recruit H part c proper sorted 12 (by decide) edgeFloor
  let f (x : Fin m) := charge R F x+charge S F x
  have extract (i : Fin 26) :
      ((List.finRange 10).filter (fun a=>G.adj (F (W.vertex i)) (A a))).length=f (W.vertex i) := by
    let rows := (List.finRange 10).filter (fun a=>G.adj (F (W.vertex i)) (A a))
    have rowsN : rows.Nodup := (List.nodup_finRange _).filter _
    have exact : rows.toFinset=contacts G A (F (W.vertex i)) := by
      ext a
      rw [List.mem_toFinset,contact_iff]
      simp [rows,relation]
    have joined := motif_charge G R' S' F pq (W.vertex i)
    change _=(touches R' _).card+(touches S' _).card at joined
    rw [shift_contacts R a,shift_contacts S b] at joined
    change rows.length=f (W.vertex i)
    rw [←List.toFinset_card_of_nodup rowsN,exact]
    exact joined
  have pack := path_cap G A F cleanCore (fun {_ _}=>motif_edges G R' S' pq bridge) short avoid W
  have pathWeights : (∑ i : Fin 26,f (W.vertex i))≤68 := by
    have listEq : (List.finRange 26).map Fin.val=List.range 26 := by decide +kernel
    dsimp only at pack
    rw [←listEq,List.map_map,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at pack
    apply le_trans _ pack
    apply Finset.sum_le_sum
    intro i _
    simpa only [Function.comp_apply,Nat.mod_eq_of_lt i.isLt] using (extract i).symm.le
  let E : Fin 26 ↪ Fin m := ⟨W.vertex,W.injective⟩
  let U := Finset.univ.map E
  have bills := complement Finset.univ U (Finset.subset_univ _) f (fun i _=>
    Nat.add_le_add (cap G R F short (clean 0) i) (cap G S F short (clean 1) i))
  have sizeU : U.card=26 := by simp [U]
  have inside : (∑ x∈U,f x)≤68 := by
    simpa [U,E,Finset.sum_map] using pathWeights
  have fee : (∑ x,f x)≤120 := by
    simp only [sizeU,Finset.card_univ,Fintype.card_fin] at bills
    omega
  have physical := C13LateTwoWindowLedger.exact_cuts G P F short @apart clean cover
  change G.edgeCount≤H.edgeCount+10+count R S+(∑ x,f x) at physical
  rw [cut] at physical
  change H.edgeCount≤260 at upper
  omega

#print axioms excludes
end Erdos556External.C13Order49OneCutReduction
