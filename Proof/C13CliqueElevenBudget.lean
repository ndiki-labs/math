module
import all C13CliqueElevenGeodesic
import all C13CliqueElevenMarkBudget
import all C13CliqueSmallExterior
import all C13OddRimBudget

/-! Christian Hissibini, private. Exclude eleven clique vertices in
the actual dense block by charging the retained geodesic and the
multiple-attachment vertices separately. -/
namespace Erdos556External.C13CliqueElevenBudget

open RamseyC12 C12CliqueExteriorPaths
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem floor_gap : ∀ b : Fin 50,38≤b.val →
    11*(b.val-11)<27+C13OddRimBudget.manuscriptFloor b.val := by decide +kernel

private theorem prefix_bound {n : Nat} (G : Graph n) {f : Fin 11 ↪ Fin n}
    (E : C13CliqueElevenGeodesic.Prefix G f) (I : List (Fin 11)) (once : I.Nodup)
    (nonempty : 0<I.length) :
    let L := I.map E.vertex
    G.edgeCountIn L+1≤L.length := by
  classical
  intro L
  let S := I.toFinset
  let near (i : Fin 11) := S.filter (fun j=>G.adj (E.vertex i) (E.vertex j)=true)
  have count (i : Fin 11) : G.degreeIn L (E.vertex i)=(near i).card := by
    unfold Graph.degreeIn
    change (I.map E.vertex).countP (G.adj (E.vertex i))=_
    rw [List.countP_map,List.countP_eq_length_filter]
    rw [←List.toFinset_card_of_nodup (once.filter _),List.toFinset_filter]
    congr 1
  have row (i : Fin 11) : G.degreeIn L (E.vertex i)≤2 := by
    rw [count]
    have subset : (near i).image Fin.val ⊆ ({i.val-1,i.val+1} : Finset Nat) := by
      intro z hz
      obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp hz
      rcases E.noChord i j (Finset.mem_filter.mp h).2 with forward|backward
      · simp [←forward]
      exact Finset.mem_insert.mpr (Or.inl (by omega))
    have bound := Finset.card_le_card subset
    rw [Finset.card_image_of_injective _ Fin.val_injective] at bound
    exact bound.trans ((Finset.card_insert_le (i.val-1) ({i.val+1} : Finset Nat)).trans (by simp))
  have populated : S.Nonempty := by
    rw [←Finset.card_pos,List.toFinset_card_of_nodup once]
    exact nonempty
  let first := S.min' populated
  have mem : first∈S := Finset.min'_mem _ _
  have firstPaid : G.degreeIn L (E.vertex first)≤1 := by
    rw [count]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have only (u : Fin 11) (hu : u∈near first) : u.val=first.val+1 := by
      obtain ⟨present,edge⟩ := Finset.mem_filter.mp hu
      have ordered : first.val≤u.val := Finset.min'_le _ _ present
      rcases E.noChord first u edge with forward|backward <;> omega
    exact Fin.ext ((only x hx).trans (only y hy).symm)
  have firstMem : E.vertex first∈L := List.mem_map.mpr ⟨first,List.mem_toFinset.mp mem,rfl⟩
  let T := L.erase (E.vertex first)
  have reordered : (E.vertex first::T).Perm L := (List.perm_cons_erase firstMem).symm
  have tLen := reordered.length_eq
  change T.length+1=L.length at tLen
  have paid := C13CliqueEdgeLedger.sum_cap T
    (G.degreeIn L) 2 (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_erase hx)
      exact row i)
  have same := (reordered.map (G.degreeIn L)).sum_eq
  change G.degreeIn L (E.vertex first)+(T.map (G.degreeIn L)).sum=(L.map (G.degreeIn L)).sum at same
  have links := C13CliqueEdgeLedger.two_times G L
  omega

theorem excludes {n : Nat} (G : Graph n) (lo : 38≤n) (hi : n≤49)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (two : (relation G).IsTwoConnected) (stable : StableCap (relation G) 20)
    (avoid : ¬G.ContainsCycle 13) (f : Fin 11 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) : False := by
  classical
  obtain ⟨E⟩ := C13CliqueElevenGeodesic.recruit G f clique lo avoid two stable
  let K := (List.finRange 11).map f
  let multi (x : Fin n) := 2≤(attachments G f x).card
  let X := (List.finRange n).filter (fun x=>decide (x∉K ∧ multi x))
  let I := (List.finRange 11).filter (fun i=>decide (¬multi (E.vertex i)))
  let P := I.map E.vertex
  let W := (List.finRange n).filter (fun x=>decide (x∉K ∧ x∉X ∧ x∉P))
  let Y := W++P
  have hK (x : Fin n) : x∈K ↔ x∈Set.range f := by simp [K,List.mem_map,Set.mem_range]
  have hX (x : Fin n) : x∈X ↔ x∉K ∧ multi x := by simp [X]
  have hI (i : Fin 11) : i∈I ↔ ¬multi (E.vertex i) := by simp [I]
  have hW (x : Fin n) : x∈W ↔ x∉K ∧ x∉X ∧ x∉P := by simp [W]
  have Xpaid (x : Fin n) (hx : x∈X) : x∉Set.range f ∧ multi x :=
    ⟨fun h=>((hX x).mp hx).1 ((hK x).mpr h),((hX x).mp hx).2⟩
  have Proom (x : Fin n) (hx : x∈P) : x∉K ∧ ¬multi x := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact ⟨fun h=>E.clean i ((hK _).mp h),(hI _).mp hi⟩
  have Yroom (x : Fin n) (hx : x∈Y) : x∉K ∧ ¬multi x := by
    rcases List.mem_append.mp hx with h|h
    · have hw := (hW x).mp h
      exact ⟨hw.1,fun m=>hw.2.1 ((hX x).mpr ⟨hw.1,m⟩)⟩
    exact Proom x h
  have iOnce : I.Nodup := (List.nodup_finRange 11).filter _
  have pOnce : P.Nodup := iOnce.map E.vertex.injective
  have xOnce : X.Nodup := (List.nodup_finRange n).filter _
  have wOnce : W.Nodup := (List.nodup_finRange n).filter _
  have xy (x : Fin n) (hx : x∈X) (y : Fin n) (hy : y∈Y) : x≠y :=
    fun eq=>(Yroom y hy).2 (eq ▸ (Xpaid x hx).2)
  have yOnce : Y.Nodup := List.nodup_append.mpr ⟨wOnce,pOnce,
    fun x hx y hy eq=>((hW x).mp hx).2.2 (eq.symm ▸ hy)⟩
  have once : ((X++Y)++K).Nodup := List.nodup_append.mpr
    ⟨List.nodup_append.mpr ⟨xOnce,yOnce,xy⟩,(List.nodup_finRange 11).map f.injective,
      fun x hx y hy eq=>((List.mem_append.mp hx).elim
        (fun h=>((hX x).mp h).1) (fun h=>(Yroom x h).1)) (eq.symm ▸ hy)⟩
  have permutation : ((X++Y)++K).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup once (List.nodup_finRange n)).mpr
    intro x
    simp only [List.mem_append,List.mem_finRange,iff_true,hW,hX,Y]
    tauto
  have kLen : K.length=11 := by simp [K]
  have yLen : Y.length=W.length+P.length := List.length_append
  have sizes := permutation.length_eq
  rw [List.length_append,List.length_append,kLen,List.length_finRange,yLen] at sizes
  have prefixStock : 9≤I.length := by
    let Slots : Finset (Fin 11) := Finset.univ.filter (fun j=>0<j.val ∧ j.val<10)
    have part : Slots⊆I.toFinset := by
      intro i hi
      obtain ⟨room,fit⟩ := (Finset.mem_filter.mp hi).2
      apply List.mem_toFinset.mpr
      apply (hI i).mpr
      unfold multi
      rw [E.bare i room fit]
      decide
    have count := Finset.card_le_card part
    rw [List.toFinset_card_of_nodup iOnce] at count
    exact (show 9≤Slots.card by decide +kernel).trans count
  have pLen : P.length=I.length := List.length_map _
  have wholePrefix : 11≤P.length+X.length := by
    let Q := (List.finRange 11).map E.vertex
    have among : Q⊆P++X := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      by_cases many : multi (E.vertex i)
      · exact List.mem_append_right _ ((hX _).mpr ⟨fun h=>E.clean i ((hK _).mp h),many⟩)
      exact List.mem_append_left _ (List.mem_map.mpr ⟨i,(hI _).mpr many,rfl⟩)
    have qOnce : Q.Nodup := (List.nodup_finRange 11).map E.vertex.injective
    simpa [Q] using qOnce.length_le_of_subset among
  have wSize : W.length≤27 := by omega
  have countK : G.edgeCountIn K≤55 := by
    have align := G.edgeCountIn_induced f f.injective (List.finRange 11)
    rw [Graph.edgeCountIn_finRange] at align
    change (G.induced f f.injective).edgeCount=G.edgeCountIn K at align
    rw [←align,←edge_count]
    exact (List.countP_le_length : (relation (G.induced f f.injective)).edgeCount≤
      (RamseyC9.edgePairs 11).length).trans (by decide)
  have pEdges := prefix_bound G E I iOnce (by omega)
  change G.edgeCountIn P+1≤P.length at pEdges
  have pCross : G.cutCount W P≤3*W.length := by
    apply C13CliqueEdgeLedger.sum_cap
    intro x hx
    change (I.map E.vertex).countP (G.adj x)≤3
    rw [List.countP_map,List.countP_eq_length_filter,←List.toFinset_card_of_nodup (iOnce.filter _)]
    apply C13CliqueEdgeLedger.narrow
    intro i hi j hj
    exact E.spread x (fun h=>((hW x).mp hx).1 ((hK x).mpr h)) i j
      (List.mem_filter.mp (List.mem_toFinset.mp hi)).2 (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
  have ⟨xEdges,markCharge⟩ := C13CliqueElevenMarkBudget.paid G f clique avoid X Y xOnce Xpaid
    (fun x hx=>⟨fun h=>(Yroom x hx).1 ((hK x).mpr h),by have := (Yroom x hx).2;unfold multi at this;omega⟩)
  change G.cutCount (X++Y) K+G.cutCount Y X≤11*X.length+Y.length at markCharge
  obtain ⟨g,nd,edgeEq⟩ := G.induced_from_list W wOnce
  let N := G.induced g nd
  have outsideFree : ¬N.ContainsCycle 13 := by
    rintro ⟨p,injective,adhere⟩
    exact avoid ⟨g∘p,nd.comp injective,adhere⟩
  have wEdges : G.edgeCountIn W≤7*W.length := by
    rw [←edgeEq]
    exact C13CliqueSmallExterior.linear N wSize outsideFree
  have ledger := (G.edgeCountIn_perm permutation).symm
  rw [Graph.edgeCountIn_finRange,G.edgeCountIn_append] at ledger
  have split := G.edgeCountIn_append Y X
  rw [G.edgeCountIn_perm (List.perm_append_comm : (Y++X).Perm (X++Y)),xEdges,Nat.add_zero] at split
  have rem := G.edgeCountIn_append W P
  change G.edgeCountIn Y=G.edgeCountIn W+G.edgeCountIn P+G.cutCount W P at rem
  have cap := floor_gap ⟨n,by omega⟩ lo
  change 11*(n-11)<27+C13OddRimBudget.manuscriptFloor n at cap
  omega

#print axioms excludes
end Erdos556External.C13CliqueElevenBudget
