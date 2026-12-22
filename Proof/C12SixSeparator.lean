module
import all C12MinimalConnectivity
import all C12SevenCliqueExclusion

/-! Christian Hissibini, private. A six-vertex deletion containing a
two-edge path cannot disconnect the actual minimal graph. -/
namespace Erdos556External.C12SixSeparator

open RamseyC12 SimpleGraph C12ExteriorGeodesic
set_option autoImplicit false

private theorem paid_cut : ∀ n : Fin 46,36≤n.val → ∀ a : Fin 46,
    a.val<n.val → step n.val+3≤a.val →
    step n.val+3≤n.val+6-a.val → n.val+6-a.val<n.val →
    ceiling a.val+ceiling (n.val+6-a.val)≤ceiling n.val+2 := by decide +kernel

private theorem degree_full {n : Nat} (G : Graph n) (minimal : MinimalAbove ceiling G)
    (large : 23≤n) {X U V : List (Fin n)}
    (cover : (X++U++V).Perm (List.finRange n))
    (cross : ∀ u∈U,∀ v∈V,G.adj u v=false)
    (width : (X++U).length=step n+2) (x : Fin n) (hx : x∈U) :
    ∀ y∈X++U,x≠y → G.adj x y=true := by
  have outside : V.countP (G.adj x)=0 := List.countP_eq_zero.mpr (by
    intro v hv
    simp [cross x hx v hv])
  have sum := cover.countP_eq (G.adj x)
  rw [List.countP_append,outside,Nat.add_zero] at sum
  have lower := minimal_degree_floor G minimal large x
  change step n+1≤(List.finRange n).countP (G.adj x) at lower
  have xIn : x∈X++U := List.mem_append_right _ hx
  have erasure := (List.perm_cons_erase xIn).countP_eq (G.adj x)
  simp only [List.countP_cons,G.loopless,Bool.false_eq_true,ite_false,Nat.add_zero] at erasure
  have order := List.length_erase_of_mem xIn
  have trivial : ((X++U).erase x).countP (G.adj x)≤((X++U).erase x).length := List.countP_le_length
  have full : ((X++U).erase x).countP (G.adj x)=((X++U).erase x).length := by omega
  have ndAll := cover.nodup_iff.mpr (List.nodup_finRange n)
  have nd : (X++U).Nodup := ndAll.sublist (List.sublist_append_left _ _)
  intro y hy different
  exact List.countP_eq_length.mp full y (nd.mem_erase_iff.mpr ⟨different.symm,hy⟩)

private theorem two_edges {n : Nat} (G : Graph n) (X : List (Fin n)) (nd : X.Nodup)
    (a b c : Fin n) (ha : a∈X) (hb : b∈X) (hc : c∈X) (ne : a≠c)
    (ab : G.adj a b=true) (bc : G.adj b c=true) : 2≤G.edgeCountIn X := by
  have ba : b≠a := by
    rintro rfl
    simpa only [G.loopless,Bool.false_eq_true] using ab
  have h := G.edgeCountIn_erase ha
  have pos : 0<G.degreeIn X a := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact (List.countP_eq_zero.mp zero b hb) ab
  have bRest := nd.mem_erase_iff.mpr ⟨ba,hb⟩
  have cRest := nd.mem_erase_iff.mpr ⟨ne.symm,hc⟩
  have positive := G.edgeCountIn_positive_of_adj (X.erase a) (nd.erase a) b c bRest cRest bc
  omega

private theorem impossible_small_side (n : Fin 46) (large : 36≤n.val)
    (G : Graph n.val) (minimal : MinimalAbove ceiling G) (avoid : ¬ContainsC12 G)
    (X U V : List (Fin n.val)) (cover : (X++U++V).Perm (List.finRange n.val))
    (cross : ∀ u∈U,∀ v∈V,G.adj u v=false)
    (size : X.length=6) (side : X.length+U.length=step n.val+2)
    (a b : Fin n.val) (ha : a∈X) (hb : b∈X) (edge : G.adj a b=true) : False := by
  classical
  have totalOnce := cover.nodup_iff.mpr (List.nodup_finRange n.val)
  have leftOnce : (X++U).Nodup := totalOnce.sublist (List.sublist_append_left _ _)
  have up := List.nodup_append.mp leftOnce
  let T := U.toFinset
  have order : 5≤Fintype.card (↥T) := by
    rw [Fintype.card_coe,List.toFinset_card_of_nodup up.2.1]
    have floor : 9≤step n.val := by unfold step;split_ifs <;> omega
    omega
  let v : Fin 5 ↪ ↥T := (Fin.castLEEmb (by simpa using order)).trans (Fintype.equivFin ↥T).symm.toEmbedding
  let w : Fin 5→Fin n.val := Subtype.val ∘ v
  have wOnce : Function.Injective w := Subtype.val_injective.comp v.injective
  have wIn (i : Fin 5) : w i∈U := List.mem_toFinset.mp (v i).property
  have off (i : Fin 5) (q : Fin n.val) (hq : q∈X) : w i≠q :=
    fun eq=>up.2.2 q hq (w i) (wIn i) eq.symm
  have universal (i : Fin 5) (q : Fin n.val) (hq : q∈X++U) (diff : w i≠q) :
      G.adj (w i) q=true :=
    degree_full G minimal (by omega) cover cross (by simpa using side) _ (wIn i) _ hq diff
  have ab : a≠b := by
    rintro rfl
    simpa only [G.loopless,Bool.false_eq_true] using edge
  let pair : Fin 2→Fin n.val := ![a,b]
  have pIn (i : Fin 2) : pair i∈X := by fin_cases i;exact ha;exact hb
  have pOnce : Function.Injective pair := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ab eq).elim | exact (ab eq.symm).elim
  have pEdge (i j : Fin 2) (diff : i≠j) : G.adj (pair i) (pair j)=true := by
    fin_cases i <;> fin_cases j
    · exact (diff rfl).elim
    · exact edge
    · exact (G.symm _ _).trans edge
    exact (diff rfl).elim
  let label : Fin 5⊕Fin 2→Fin n.val := Sum.elim w pair
  have combined : Function.Injective label := by
    intro i j equal
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (wOnce equal)
      | inr j => exact (off i _ (pIn j) equal).elim
    | inr i =>
      cases j with
      | inl j => exact (off j _ (pIn i) equal.symm).elim
      | inr j => exact congrArg Sum.inr (pOnce equal)
  have joined (i j : Fin 5⊕Fin 2) (diff : i≠j) : G.adj (label i) (label j)=true := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact universal i _ (List.mem_append_right _ (wIn j)) (fun eq=>diff (congrArg Sum.inl (wOnce eq)))
      | inr j => exact universal i _ (List.mem_append_left _ (pIn j)) (off i _ (pIn j))
    | inr i =>
      cases j with
      | inl j =>
        rw [G.symm]
        exact universal j _ (List.mem_append_left _ (pIn i)) (off j _ (pIn i))
      | inr j => exact pEdge i j (fun eq=>diff (congrArg Sum.inr eq))
  let g : Fin 7→Fin 5⊕Fin 2 := ![.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inr 0,.inr 1]
  have gOnce : Function.Injective g := by decide +kernel
  exact C12SevenCliqueExclusion.excludes_seven_clique n large G minimal avoid (label ∘ g)
    (combined.comp gOnce) (fun i j diff=>joined (g i) (g j) (fun eq=>diff (gOnce eq)))

theorem connected (n : Fin 46) (large : 36≤n.val) (G : Graph n.val)
    (minimal : MinimalAbove ceiling G) (avoid : ¬ContainsC12 G)
    (S : Set (Fin n.val)) (size : S.ncard≤6)
    (a b c : Fin n.val) (aIn : a∈S) (bIn : b∈S) (cIn : c∈S)
    (different : a≠c) (ab : G.adj a b=true) (bc : G.adj b c=true) :
    ((physicalGraph G).induce Sᶜ).Connected := by
  classical
  by_cases small : S.ncard≤5
  · exact C12MinimalConnectivity.after_deleting G minimal large (by omega) S small
      (fun _=>⟨a,aIn,b,bIn,ab⟩)
  apply C12MinimalConnectivity.from_list_separators (physicalGraph G) (List.finRange n.val)
    (List.nodup_finRange _) (fun _=>List.mem_finRange _) S (by simp;omega)
  intro X U V _ members partition UNonempty VNonempty separated
  have cover : (X++U++V).Perm (List.finRange n.val) :=
    ((List.perm_append_comm : (X++U).Perm (U++X)).append_right V).trans partition
  have swap : (X++V++U).Perm (List.finRange n.val) := by
    have perm : (V++U).Perm (U++V) := List.perm_append_comm
    have equal : (X++V++U).Perm (X++U++V) := by
      simpa only [List.append_assoc] using (perm.append_left X)
    exact equal.trans cover
  have cross (u : Fin n.val) (hu : u∈U) (v : Fin n.val) (hv : v∈V) : G.adj u v=false := by
    cases h : G.adj u v
    · rfl
    exact (separated u hu v hv h).elim
  have reverse (v : Fin n.val) (hv : v∈V) (u : Fin n.val) (hu : u∈U) : G.adj v u=false :=
    (G.symm _ _).trans (cross u hu v hv)
  have allOnce := cover.nodup_iff.mpr (List.nodup_finRange n.val)
  have nd : X.Nodup := (allOnce.sublist (List.sublist_append_left _ _)).sublist (List.sublist_append_left _ _)
  have image : (X.toFinset:Set (Fin n.val))=S := Set.ext (fun x=>List.mem_toFinset.trans (members x))
  have s : X.length=6 := by
    have same := congrArg Set.ncard image
    rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup nd] at same
    omega
  have sideU := minimal_separator_side_size G minimal (by omega) X U V cover UNonempty cross
  have sideV := minimal_separator_side_size G minimal (by omega) X V U swap VNonempty reverse
  have Ua := (members a).mpr aIn
  have Ub := (members b).mpr bIn
  by_cases exactU : X.length+U.length=step n.val+2
  · exact impossible_small_side n large G minimal avoid X U V cover cross s exactU a b Ua Ub ab
  by_cases exactV : X.length+V.length=step n.val+2
  · exact impossible_small_side n large G minimal avoid X V U swap reverse s exactV a b Ua Ub ab
  have uPos : 0 < U.length := List.length_pos_iff.mpr UNonempty
  have vPos : 0 < V.length := List.length_pos_iff.mpr VNonempty
  have order := cover.length_eq
  simp only [List.length_append,List.length_finRange] at order
  have exactSide : n.val+6-(X.length+U.length)=X.length+V.length := by omega
  have cap := paid_cut n large ⟨X.length+U.length,by omega⟩ (by dsimp;omega)
      (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
  change ceiling (X.length+U.length)+ceiling (n.val+6-(X.length+U.length))≤ceiling n.val+2 at cap
  rw [exactSide] at cap
  have paid := minimal_separator_budget G minimal X U V cover UNonempty VNonempty cross
  have count := two_edges G X nd a b c Ua Ub ((members c).mpr cIn) different ab bc
  have boundary := minimal.1
  omega

#print axioms connected

end Erdos556External.C12SixSeparator
