module
import all C12EarCutSide
import all C12SixSeparator

/-! Christian Hissibini, private. The maximal retained ear and
one additional vertex cannot separate the minimal graph in the
four-clique or triangle branch. -/
namespace Erdos556External.C12MaximalEarSeparator

open RamseyC12 SimpleGraph C12ExteriorGeodesic C12CliqueEar
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem cut_table : ∀ n : Fin 46,36≤n.val → ∀ k : Fin 9,6≤k.val →
    ∀ d : Fin 10,k.val≤d.val → d.val≤k.val+1 → ∀ a : Fin 46,
    a.val<n.val → step n.val+C12EarCutSide.increment k.val≤a.val →
    step n.val+C12EarCutSide.increment k.val≤n.val+d.val-a.val → n.val+d.val-a.val<n.val →
    ceiling a.val+ceiling (n.val+d.val-a.val)≤ceiling n.val+k.val-1 := by decide +kernel

private theorem edge_budget {n : Nat} (G : Graph n) (p : List (Fin n))
    (once : p.Nodup) (adjacent : p.IsChain (fun x y=>G.adj x y=true))
    (X : List (Fin n)) (distinct : X.Nodup) (inside : ∀ x∈p,x∈X) :
    p.length-1 ≤ G.edgeCountIn X := by
  induction p generalizing X with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b tail =>
      obtain ⟨edge,rest⟩ := List.isChain_cons_cons.mp adjacent
      have aIn := inside a List.mem_cons_self
      have bIn := inside b (List.mem_cons_of_mem _ List.mem_cons_self)
      have suffix : ∀ x∈b::tail,x∈X.erase a := by
        intro x hx
        apply distinct.mem_erase_iff.mpr
        exact ⟨fun e=>(List.nodup_cons.mp once).1 (e ▸ hx),
          inside x (List.mem_cons_of_mem _ hx)⟩
      have lower := ih (List.nodup_cons.mp once).2 rest (X.erase a) (distinct.erase a) suffix
      have decomp := G.edgeCountIn_erase aIn
      have positive : 0<G.degreeIn X a := by
        apply Nat.pos_of_ne_zero
        intro h
        exact (List.countP_eq_zero.mp h b bIn) edge
      simp only [List.length_cons] at lower ⊢
      omega

theorem connected {r k : Nat} (n : Fin 46) (large : 36≤n.val) (G : Graph n.val)
    (minimal : MinimalAbove ceiling G) (avoid : ¬ContainsC12 G) {f : Fin r→Fin n.val}
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (noLarger : ∀ h : Fin (r+1)→Fin n.val,Function.Injective h →
      (∀ i j,i≠j → G.adj (h i) (h j)=true) → False)
    (sizes : (r=3 ∧ 6≤k ∧ k≤8) ∨ (r=4 ∧ 4≤k ∧ k≤7))
    {kp : 1≤k} (A : Ear G f k kp) (blocked : Ear G f (k+1) (by omega) → False)
    (z : Fin n.val) : ((physicalGraph G).induce (Set.range A.interior∪{z})ᶜ).Connected := by
  classical
  let I := Set.range A.interior
  let S := I∪({z}:Set (Fin n.val))
  have sizeI : I.ncard=k := by
    rw [Set.ncard_range_of_injective A.distinct,Nat.card_eq_fintype_card,Fintype.card_fin]
  have top : k≤8 := by rcases sizes with ⟨_,_,b⟩ | ⟨_,_,b⟩ <;> omega
  have bottom : 4≤k := by rcases sizes with ⟨_,b,_⟩ | ⟨_,b,_⟩ <;> omega
  have dHigh : S.ncard≤k+1 := by
    have b := Set.ncard_union_le I ({z}:Set (Fin n.val))
    rwa [sizeI,Set.ncard_singleton] at b
  have dLow : k≤S.ncard := sizeI ▸ Set.ncard_le_ncard Set.subset_union_left
  by_cases short : k≤5
  · let a : Fin k := ⟨0,by omega⟩
    let b : Fin k := ⟨1,by omega⟩
    let c : Fin k := ⟨2,by omega⟩
    have different : A.interior a≠A.interior c := by
      intro eq
      have same := congrArg Fin.val (A.distinct eq)
      change 0=2 at same
      omega
    exact C12SixSeparator.connected n large G minimal avoid S (by omega)
      (A.interior a) (A.interior b) (A.interior c)
      (Or.inl ⟨a,rfl⟩) (Or.inl ⟨b,rfl⟩) (Or.inl ⟨c,rfl⟩)
      different (A.steps a b rfl) (A.steps b c rfl)
  have longSizes : (r=3 ∧ 6≤k ∧ k≤8) ∨ (r=4 ∧ 6≤k ∧ k≤7) := by rcases sizes with h | h;exact Or.inl h;exact Or.inr ⟨h.1,by omega,h.2.2⟩
  apply C12MinimalConnectivity.from_list_separators (physicalGraph G) (List.finRange n.val)
    (List.nodup_finRange _) (fun _=>List.mem_finRange _) S (by simp;omega)
  intro X U V _ members partition UNonempty VNonempty noCross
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
    exact (noCross u hu v hv h).elim
  have reverse (v : Fin n.val) (hv : v∈V) (u : Fin n.val) (hu : u∈U) : G.adj v u=false :=
    (G.symm _ _).trans (cross u hu v hv)
  have ndX : X.Nodup := ((cover.nodup_iff.mpr (List.nodup_finRange _)).sublist
    (List.sublist_append_left _ _)).sublist (List.sublist_append_left _ _)
  have image : (X.toFinset:Set (Fin n.val))=S := Set.ext (fun x=>List.mem_toFinset.trans (members x))
  have s : X.length=S.ncard := by
    have same := congrArg Set.ncard image
    rwa [Set.ncard_coe_finset,List.toFinset_card_of_nodup ndX] at same
  have wide (left right : List (Fin n.val))
      (perm : (X++left++right).Perm (List.finRange n.val)) (existsLeft : left≠[])
      (separation : ∀ u∈left,∀ v∈right,G.adj u v=false) :
      step n.val+C12EarCutSide.increment k≤X.length+left.length := by
    let L : Set (Fin n.val) := left.toFinset
    have allOnce := perm.nodup_iff.mpr (List.nodup_finRange _)
    have joinOnce := allOnce.sublist (List.sublist_append_left _ _)
    obtain ⟨lx,ln,safe⟩ := List.nodup_append.mp joinOnce
    have leftIn : L.Nonempty := by
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil left existsLeft
      exact ⟨x,List.mem_toFinset.mpr hx⟩
    have apart : Disjoint L S := Set.disjoint_left.mpr (fun x hL hS=>
      safe x ((members x).mpr hS) x (List.mem_toFinset.mp hL) rfl)
    have noLeaving : ∀ u∈L,∀ v∉L∪S,¬(physicalGraph G).Adj u v := by
      intro u hu v hv edge
      have place := perm.mem_iff.mpr (List.mem_finRange v)
      have final : v∈right := (List.mem_append.mp place).resolve_left (fun h=>
        hv ((List.mem_append.mp h).elim (fun h=>Or.inr ((members v).mp h))
          (fun h=>Or.inl (List.mem_toFinset.mpr h))))
      have noEdge := separation u (List.mem_toFinset.mp hu) v final
      rw [show G.adj u v=true from edge] at noEdge
      cases noEdge
    have width := C12EarCutSide.lower n large G minimal avoid once clique noLarger longSizes A blocked
      z L leftIn apart noLeaving
    change step n.val+C12EarCutSide.increment k≤(L∪S).ncard at width
    rw [Set.ncard_union_eq apart,←s] at width
    change step n.val+C12EarCutSide.increment k≤((left.toFinset:Set (Fin n.val))).ncard+X.length at width
    rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup ln] at width
    omega
  have left := wide U V cover UNonempty cross
  have right := wide V U swap VNonempty reverse
  let path := (List.finRange k).map A.interior
  have pathOnce : path.Nodup := (List.nodup_finRange _).map A.distinct
  have pathEdges : path.IsChain (fun x y=>G.adj x y=true) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have bound : i+1<k := by simpa [path] using hi
    simpa [path] using A.steps ⟨i,by omega⟩ ⟨i+1,bound⟩ rfl
  have pathIn (x : Fin n.val) (hx : x∈path) : x∈X := by
    obtain ⟨i,_,eq⟩ := List.mem_map.mp hx
    exact (members x).mpr (Or.inl ⟨i,eq⟩)
  have paid := edge_budget G path pathOnce pathEdges X ndX pathIn
  have length : path.length=k := by simp [path]
  rw [length] at paid
  have uPos := List.length_pos_iff.mpr UNonempty
  have vPos := List.length_pos_iff.mpr VNonempty
  have order := cover.length_eq
  simp only [List.length_append,List.length_finRange] at order
  have recovered : n.val+X.length-(X.length+U.length)=X.length+V.length := by omega
  have cap := cut_table n large ⟨k,by omega⟩ (by dsimp;omega) ⟨X.length,by omega⟩
    (by dsimp;omega) (by dsimp;omega) ⟨X.length+U.length,by omega⟩ (by dsimp;omega)
    left (by dsimp;rw [recovered];exact right) (by dsimp;rw [recovered];omega)
  change ceiling (X.length+U.length)+ceiling (n.val+X.length-(X.length+U.length))≤ceiling n.val+k-1 at cap
  rw [recovered] at cap
  have budget := minimal_separator_budget G minimal X U V cover UNonempty VNonempty cross
  have above := minimal.1
  omega

set_option pp.fullNames true in
#check @connected
#print axioms connected

end Erdos556External.C12MaximalEarSeparator
