module
import all C12EarSeparatorWidth
import all C12CliqueOnlyCutSide

/-! Christian Hissibini, private. Derive the wide-side lower bound
for an actual separator containing the retained maximal ear. -/
namespace Erdos556External.C12EarCutSide

open RamseyC12 SimpleGraph C12ExteriorGeodesic C12CliqueEar C12CliqueExteriorPaths C12CliqueCutPacking
set_option autoImplicit false

def increment (k : Nat) : Nat := if k=6 then 5 else k/2+3

private theorem clique_of_set {n r : Nat} {G : Graph n} (S : Set (Fin n)) (wide : r+1≤S.ncard)
    (edges : ∀ x∈S,∀ y∈S,x≠y → G.adj x y=true)
    (noLarger : ∀ h : Fin (r+1)→Fin n,Function.Injective h →
      (∀ i j,i≠j → G.adj (h i) (h j)=true) → False) : False := by
  classical
  have count : S.ncard=Fintype.card S := Nat.card_eq_fintype_card
  let select : Fin (r+1)↪S :=
    (Fin.castLEEmb (wide.trans_eq count)).trans (Fintype.equivFin S).symm.toEmbedding
  let label (a : Fin (r+1)) : Fin n := (select a).val
  have once : Function.Injective label := Subtype.val_injective.comp select.injective
  exact noLarger label once (fun i j different=>
    edges _ (select i).property _ (select j).property (fun eq=>different (once eq)))

theorem lower {r k : Nat} (n : Fin 46) (large : 36≤n.val) (G : Graph n.val)
    (minimal : MinimalAbove ceiling G) (avoid : ¬ContainsC12 G) {f : Fin r→Fin n.val}
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (noLarger : ∀ h : Fin (r+1)→Fin n.val,Function.Injective h →
      (∀ i j,i≠j → G.adj (h i) (h j)=true) → False)
    (sizes : (r=3 ∧ 6≤k ∧ k≤8) ∨ (r=4 ∧ 6≤k ∧ k≤7))
    {kp : 1≤k} (A : Ear G f k kp) (blocked : Ear G f (k+1) (by omega) → False)
    (z : Fin n.val) (U : Set (Fin n.val)) (nonempty : U.Nonempty)
    (offU : Disjoint U (Set.range A.interior∪{z}))
    (noCross : ∀ u∈U,∀ v∉U∪(Set.range A.interior∪{z}),¬(physicalGraph G).Adj u v) :
    step n.val+increment k≤(U∪(Set.range A.interior∪{z})).ncard := by
  classical
  let H := physicalGraph G
  let I := Set.range A.interior
  let Q := Set.range f
  let S := U∪(I∪{z})
  have inside : I⊆S := fun _ h=>Or.inr (Or.inl h)
  have caseR : r=3 ∨ r=4 := sizes.imp And.left And.left
  have caseK : 6≤k ∧ k≤8 := by rcases sizes with ⟨_,l,h⟩ | ⟨_,l,h⟩ <;> omega
  have outsideI {u : Fin n.val} (hu : u∈U) : u∉I :=
    fun near=>Set.disjoint_left.mp offU hu (Or.inl near)
  have neighbors (u : Fin n.val) (hu : u∈U) : H.neighborSet u⊆S :=
    fun v edge=>Classical.byContradiction (fun absent=>noCross u hu v absent edge)
  have degree (u : Fin n.val) : step n.val+1≤(H.neighborSet u).ncard :=
    C12DenseCliqueAttachment.min_degree G minimal large u
  obtain ⟨x,hx,xOff⟩ : ∃ x∈U,x∉Q := by
    by_contra! allQ
    obtain ⟨a,ha⟩ := nonempty
    have contain : Q⊆S := by
      rintro _ ⟨i,rfl⟩
      by_contra missing
      obtain ⟨j,hj⟩ := allQ a ha
      have different : j≠i := by
        intro eq
        exact missing (Or.inl (show f i∈U from (hj.symm.trans (congrArg f eq)) ▸ ha))
      apply noCross a ha (f i) missing
      rw [←hj]
      exact clique j i different
    by_cases zQ : z∈Q
    · let P := Q\{z}
      have others : P⊆U := by
        intro v hv
        rcases contain hv.1 with here | there
        · exact here
        rcases there with inI | same
        · obtain ⟨i,eq⟩ := inI
          obtain ⟨j,other⟩ := hv.1
          exact (A.outside i j (eq.trans other.symm)).elim
        exact (hv.2 same).elim
      have field : S⊆I∪Q := by
        intro v place
        exact place.elim (fun h=>Or.inr (allQ v h)) (fun h=>h.elim Or.inl (fun eq=>Or.inr (eq.symm ▸ zQ)))
      have sizeI : I.ncard=k := by rw [Set.ncard_range_of_injective A.distinct,Nat.card_eq_fintype_card,Fintype.card_fin]
      have sizeQ : Q.ncard=r := by rw [Set.ncard_range_of_injective once,Nat.card_eq_fintype_card,Fintype.card_fin]
      have rsmall : r+k≤11 := by rcases sizes with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> omega
      have contacts (v : Fin n.val) (hv : v∈P) (i : Fin k) : G.adj v (A.interior i)=true := by
        by_contra nonedge
        obtain ⟨j,eq⟩ := hv.1
        have pay := C12SixCliqueAnchors.two_missing (degree v) ((neighbors v (others hv)).trans field)
          (Or.inr hv.1) (Or.inl (show A.interior i∈I from ⟨i,rfl⟩))
          (fun same=>A.outside i j (same.symm.trans eq.symm)) H.irrefl nonedge
        have cap := Set.ncard_union_le I Q
        change step n.val+1+2≤(I∪Q).ncard at pay
        rw [sizeI,sizeQ] at cap
        have floor : 9≤step n.val := by unfold step;split_ifs <;> omega
        omega
      let a : Fin k := ⟨0,by omega⟩
      let b : Fin k := ⟨1,by omega⟩
      have ab : a≠b := fun eq=>by have h:=congrArg Fin.val eq;change 0=1 at h;omega
      let W : Set (Fin n.val) := {A.interior a,A.interior b}
      have wSize : W.ncard=2 := Set.ncard_pair (fun eq=>ab (A.distinct eq))
      have sizeP : P.ncard+1=r := by
        have split : P∪{z}=Q := Set.sdiff_union_of_subset (by simpa only [Set.singleton_subset_iff] using zQ)
        have disj : Disjoint P ({z}:Set (Fin n.val)) := Set.disjoint_left.mpr (fun _ a b=>a.2 b)
        rw [←split,Set.ncard_union_eq disj,Set.ncard_singleton] at sizeQ
        exact sizeQ
      have disjoint : Disjoint P W := Set.disjoint_left.mpr (by
        intro v hv hw
        obtain ⟨j,eq⟩ := hv.1
        rcases hw with left | right
        · exact A.outside a j (left.symm.trans eq.symm)
        exact A.outside b j (right.symm.trans eq.symm))
      have joined : ∀ u∈P∪W,∀ v∈P∪W,u≠v → G.adj u v=true := by
        intro u hu v hv ne
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · obtain ⟨i,eqI⟩ := hu.1
          obtain ⟨j,eqJ⟩ := hv.1
          rw [←eqI,←eqJ]
          exact clique i j (fun eq=>ne (eqI.symm.trans (eq ▸ eqJ)))
        · rcases hv with eq | eq
          · exact eq.symm ▸ contacts u hu a
          exact eq.symm ▸ contacts u hu b
        · rw [G.symm]
          rcases hu with eq | eq
          · exact eq.symm ▸ contacts v hv a
          exact eq.symm ▸ contacts v hv b
        rcases hu with hU | hU <;> rcases hv with hV | hV
        · exact (ne (hU.trans hV.symm)).elim
        · exact hU.symm ▸ hV.symm ▸ A.steps a b rfl
        · exact hU.symm ▸ hV.symm ▸ (G.symm _ _).trans (A.steps a b rfl)
        exact (ne (hU.trans hV.symm)).elim
      exact clique_of_set (P∪W) (by rw [Set.ncard_union_eq disjoint,wSize];omega) joined noLarger
    apply C12CliqueOnlyCutSide.excludes n large G minimal avoid once clique sizes A z
    intro w wR wI wz
    have notQ : w∉Q := fun ⟨j,eq⟩=>outside_spec.mp wR j eq.symm
    have notS : w∉S := fun h=>h.elim (fun h=>notQ (allQ w h)) (fun h=>h.elim wI wz)
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have location : f j∈S := contain ⟨j,rfl⟩
    rcases location with inU | inI | equal
    · exact noCross (f j) inU w notS (show H.Adj w (f j) from attached hj).symm
    · obtain ⟨i,eq⟩ := inI
      exact A.outside i j eq
    exact zQ ⟨j,equal⟩
  have xFresh (i : Fin k) : x≠A.interior i := fun eq=>outsideI hx ⟨i,eq.symm⟩
  have base := C12EarSeparatorWidth.side_size A blocked S inside (Or.inl hx)
    (fun j eq=>xOff ⟨j,eq.symm⟩) xFresh (neighbors x hx)
  have degX := degree x
  change (H.neighborSet x).ncard+1+k/2≤S.ncard at base
  change step n.val+increment k≤S.ncard
  by_cases six : k=6
  · unfold increment
    rw [if_pos six]
    omega
  by_contra! narrow
  have tight (u : Fin n.val) : S.ncard≤(H.neighborSet u).ncard+1+k/2 := by
    have lower := degree u
    rw [increment,ite_eq_right six] at narrow
    omega
  by_cases allClique : Q⊆S
  · let g : Fin (r+1)→Fin n.val := Fin.lastCases x f
    have gLast : g (Fin.last r)=x := Fin.lastCases_last
    have gInit (i : Fin r) : g i.castSucc=f i := Fin.lastCases_castSucc i
    have edgeX (i : Fin r) : G.adj x (f i)=true := by
      have qIn := allClique (show f i∈Q from ⟨i,rfl⟩)
      have offQ := fun j (eq : x=f j)=>xOff ⟨j,eq.symm⟩
      have qFresh : f i∉I := fun ⟨j,eq⟩=>A.outside j i eq
      exact C12EarSeparatorWidth.no_extra_miss A blocked S inside (Or.inl hx) qIn (offQ i)
        offQ xFresh qFresh (neighbors x hx) (tight x)
    have inj : Function.Injective g := by
      intro a b same
      induction a using Fin.lastCases <;> induction b using Fin.lastCases
      · rfl
      · rw [gLast,gInit] at same
        exact (xOff ⟨_,same.symm⟩).elim
      · rw [gLast,gInit] at same
        exact (xOff ⟨_,same⟩).elim
      rw [gInit,gInit] at same
      exact congrArg Fin.castSucc (once same)
    apply noLarger g inj
    intro a b distinct
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    · exact (distinct rfl).elim
    · rw [gLast,gInit]
      exact edgeX _
    · rw [gLast,gInit,G.symm]
      exact edgeX _
    rw [gInit,gInit]
    exact clique _ _ (fun e=>distinct (congrArg Fin.castSucc e))
  have noQ (u : Fin n.val) (hu : u∈U) : u∉Q := by
    rintro ⟨a,rfl⟩
    apply allClique
    rintro _ ⟨b,rfl⟩
    by_contra away
    have distinct : a≠b := fun eq=>away (Or.inl (eq ▸ hu))
    exact noCross (f a) hu (f b) away (clique a b distinct)
  have union := Set.ncard_union_le U (I∪{z})
  have sizeI : I.ncard=k := by rw [Set.ncard_range_of_injective A.distinct,Nat.card_eq_fintype_card,Fintype.card_fin]
  have addOne := Set.ncard_union_le I ({z}:Set (Fin n.val))
  rw [sizeI,Set.ncard_singleton] at addOne
  change S.ncard≤U.ncard+(I∪({z}:Set (Fin n.val))).ncard at union
  have degreeFloor : 9≤step n.val := by unfold step;split_ifs <;> omega
  have wide : r+1≤U.ncard := by
    rcases caseR with rfl | rfl <;> omega
  apply clique_of_set U wide _ noLarger
  intro u uIn v vIn different
  exact C12EarSeparatorWidth.no_extra_miss A blocked S inside (Or.inl uIn) (Or.inl vIn)
    different (fun j eq=>noQ u uIn ⟨j,eq.symm⟩)
    (fun i eq=>outsideI uIn ⟨i,eq.symm⟩) (outsideI vIn) (neighbors u uIn) (tight u)

#print axioms lower

end Erdos556External.C12EarCutSide
