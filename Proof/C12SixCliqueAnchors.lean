module
import all C12SixSeparator
import all C12DenseCliqueAttachment

/-! Christian Hissibini, private. The original ear can always use two
anchors that leave an active clique vertex available in the exterior. -/
namespace Erdos556External.C12SixCliqueAnchors

open RamseyC12 SimpleGraph C12CliqueEar C12ExteriorGeodesic
set_option autoImplicit false

theorem two_missing {n δ : Nat} {H : SimpleGraph (Fin n)} {x : Fin n}
    (minimum : δ≤(H.neighborSet x).ncard) {S : Set (Fin n)} (within : H.neighborSet x⊆S)
    {y z : Fin n} (yIn : y∈S) (zIn : z∈S) (different : y≠z)
    (noY : ¬H.Adj x y) (noZ : ¬H.Adj x z) : δ+2≤S.ncard := by
  let missing : Set (Fin n) := {y,z}
  have card : missing.ncard=2 := Set.ncard_pair different
  have sep : Disjoint (H.neighborSet x) missing := Set.disjoint_left.mpr (by
    intro v near lost
    rcases lost with same | same
    · exact noY (same ▸ near)
    exact noZ (same ▸ near))
  have union : H.neighborSet x∪missing⊆S := by
    rintro v (neighbor | same | same)
    · exact within neighbor
    · exact same.symm ▸ yIn
    exact same.symm ▸ zIn
  have bound := Set.ncard_le_ncard union
  rw [Set.ncard_union_eq sep,card] at bound
  omega

theorem with_interior_connected (n : Fin 46) (large : 36≤n.val)
    (G : Graph n.val) (minimal : MinimalAbove ceiling G) (avoid : ¬ContainsC12 G)
    {f : Fin 6→Fin n.val} {k : Nat} (lo : 4≤k) (hi : k≤5) (B : Ear G f k (by omega))
    (S : Set (Fin n.val)) (size : S.ncard≤6) (hold : Set.range B.interior⊆S) :
    ((physicalGraph G).induce Sᶜ).Connected := by
  let v (i : Fin 3) : Fin n.val := B.interior (Fin.castLE (by omega) i)
  have get (i : Fin 3) : v i∈S := hold ⟨_,rfl⟩
  have ne : v 0≠v 2 := by
    intro eq
    have same := congrArg Fin.val (B.distinct eq)
    exact (by decide : (0 : Nat)≠2) same
  exact C12SixSeparator.connected n large G minimal avoid S size
    (v 0) (v 1) (v 2) (get 0) (get 1) (get 2) ne (B.steps _ _ rfl) (B.steps _ _ rfl)

private theorem stays {V : Type} {H : SimpleGraph V} {a b : V} (p : H.Walk a b)
    {good : V→Prop} (closed : ∀ u v,good u → H.Adj u v → good v) (begin : good a) : good b := by
  induction p with
  | nil => exact begin
  | cons edge tail ih => exact ih (closed _ _ begin edge)

private theorem has_attachment (n : Fin 46) (large : 36≤n.val)
    (G : Graph n.val) (minimal : MinimalAbove ceiling G) (avoid : ¬ContainsC12 G)
    {f : Fin 6→Fin n.val} (once : Function.Injective f)
    {k : Nat} (lo : 4≤k) (hi : k≤5) (B : Ear G f k (by omega)) :
    ∃ p : Fin 6, ∃ x : ↥((Set.range B.interior∪Set.range f)ᶜ), G.adj x.val (f p)=true := by
  classical
  let I := Set.range B.interior
  let Q := Set.range f
  let H := physicalGraph G
  have ordI : I.ncard=k := by
    rw [Set.ncard_range_of_injective B.distinct,Nat.card_eq_fintype_card,Fintype.card_fin]
  have ordQ : Q.ncard=6 := by
    rw [Set.ncard_range_of_injective once,Nat.card_eq_fintype_card,Fintype.card_fin]
  have connect := with_interior_connected n large G minimal avoid lo hi B I (by omega) (fun _ h=>h)
  have size := Set.ncard_union_le I Q
  have someOuter : ∃ x : Fin n.val,x∉I∪Q := by
    by_contra! full
    have eq : I∪Q=Set.univ := Set.eq_univ_of_forall full
    rw [eq,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at size
    omega
  obtain ⟨x,off⟩ := someOuter
  by_contra! absent
  let q : ↥Iᶜ := ⟨f 0,by rintro ⟨j,e⟩;exact B.outside j 0 e⟩
  let z : ↥Iᶜ := ⟨x,fun h=>off (Or.inl h)⟩
  obtain ⟨path⟩ := connect q z
  have reached : z.val∈Q := stays path (good := fun v=>v.val∈Q) (by
    intro u v inU edge
    by_contra notQ
    obtain ⟨p,eq⟩ := inU
    let t : ↥((I∪Q)ᶜ) := ⟨v.val,fun h=>h.elim v.property notQ⟩
    have hit : H.Adj v.val u.val := (show H.Adj u.val v.val from edge).symm
    exact absent p t (by change H.Adj v.val (f p);rw [eq];exact hit)) ⟨0,rfl⟩
  exact off (Or.inr reached)

theorem choose (n : Fin 46) (large : 36≤n.val)
    (G : Graph n.val) (minimal : MinimalAbove ceiling G) (avoid : ¬ContainsC12 G)
    {f : Fin 6→Fin n.val} (once : Function.Injective f)
    {k : Nat} (lo : 4≤k) (hi : k≤5) (B : Ear G f k (by omega)) :
    ∃ E : Ear G f k (by omega), E.interior=B.interior ∧
      ∃ p : Fin 6, p∉({E.start,E.finish} : Set (Fin 6)) ∧
        ∃ x : ↥((Set.range E.interior∪Set.range f)ᶜ), G.adj x.val (f p)=true := by
  classical
  let I := Set.range B.interior
  let Q := Set.range f
  let A : Set (Fin 6) := {B.start,B.finish}
  let H := physicalGraph G
  by_cases fresh : ∃ p : Fin 6,p∉A ∧ ∃ x : ↥((I∪Q)ᶜ), G.adj x.val (f p)=true
  · exact ⟨B,rfl,fresh⟩
  have inactive : ∀ q∉A,∀ x : ↥((I∪Q)ᶜ),¬H.Adj x.val (f q) := by
    intro q no x h
    exact fresh ⟨q,no,x,h⟩
  obtain ⟨p,x,edge⟩ := has_attachment n large G minimal avoid once lo hi B
  have inA : p∈A := by by_contra outside;exact fresh ⟨p,outside,x,edge⟩
  have ordI : I.ncard=k := by
    rw [Set.ncard_range_of_injective B.distinct,Nat.card_eq_fintype_card,Fintype.card_fin]
  have ordQ : Q.ncard=6 := by
    rw [Set.ncard_range_of_injective once,Nat.card_eq_fintype_card,Fintype.card_fin]
  have union := Set.ncard_union_le I Q
  have width : 2≤Fintype.card ↥Aᶜ := by
    have size : A.ncard=2 := Set.ncard_pair B.different
    have card := Set.ncard_add_ncard_compl A
    rw [size,Nat.card_eq_fintype_card,Fintype.card_fin] at card
    change 2+Nat.card ↥Aᶜ=6 at card
    rw [Nat.card_eq_fintype_card] at card
    omega
  let available : Fin 2 ↪ ↥Aᶜ := (Fin.castLEEmb (by simpa using width)).trans (Fintype.equivFin ↥Aᶜ).symm.toEmbedding
  let a := (available 0).val
  let b := (available 1).val
  have different : a≠b := fun eq=>(by decide : (0 : Fin 2)≠1) (available.injective (Subtype.ext eq))
  have sees (q : Fin 6) (off : q∉A) (i : Fin k) : H.Adj (f q) (B.interior i) := by
    by_contra absent
    have within : H.neighborSet (f q)⊆I∪Q := by
      intro y near
      by_contra no
      exact inactive q off ⟨y,no⟩ (show H.Adj (f q) y from near).symm
    have floor := C12DenseCliqueAttachment.min_degree G minimal large (f q)
    have pay := two_missing floor within (Or.inr (show f q∈Q from ⟨q,rfl⟩))
      (Or.inl (show B.interior i∈I from ⟨i,rfl⟩)) (B.outside i q).symm
      (H.irrefl) absent
    have stepLow : 9≤step n.val := by unfold step;split_ifs <;> omega
    omega
  let E : Ear G f k (by omega) :=
    { start := a
      finish := b
      different := different
      interior := B.interior
      distinct := B.distinct
      outside := B.outside
      enters := sees a (available 0).property _
      steps := B.steps
      leaves := (sees b (available 1).property _).symm }
  have pOutside : p∉({E.start,E.finish} : Set (Fin 6)) := by
    rintro (eq | eq)
    · change p=a at eq
      exact (available 0).property (show a∈A from eq ▸ inA)
    have same : p=b := eq
    exact (available 1).property (show b∈A from same ▸ inA)
  exact ⟨E,rfl,p,pOutside,x,edge⟩

#print axioms with_interior_connected
#print axioms choose

end Erdos556External.C12SixCliqueAnchors
