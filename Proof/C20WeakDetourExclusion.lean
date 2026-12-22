module
import all C20WeakDetourTransport

namespace Erdos556External.C20WeakDetourExclusion
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open C32WeakDetourData (Core Label)
open PathDoubleSweep (contacts)
open C20WeakDetourData C20WeakDetourTransport
open scoped Classical
set_option autoImplicit false
universe u

theorem anchor_or_almost {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 14≤δ) (roof : p≤17) (small : q≤6)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (b c : Exterior P Q apart) (i : Core q)
    (avoidB : ¬G.Adj (Q.vertex i) b.val.val) (avoidC : ¬G.Adj (Q.vertex i) c.val.val) :
    (∃ z : Exterior P Q apart,z≠b ∧ z≠c ∧ G.Adj (Q.vertex i) z.val.val) ∨
    (∃ d : Core q,∀ j : Core q,j≠i → j≠d → G.Adj (Q.vertex i) (Q.vertex j)) := by
  classical
  let x : Outside P := ⟨Q.vertex i,fun j=>apart j i⟩
  let Z := Exterior P Q apart
  let N := (Finset.univ : Finset Z).filter (fun z=>G.Adj x.val z.val.val)
  have main := BicycleLengthBound.contacts_sparse G P standard x.val x.property
  have qCap : contacts Q x.val≤q := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i
  have lower := minimum x.val
  rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
    exterior_rows G P Q apart (fun _=>x) 0] at lower
  have outside : Fintype.card {z : Z // G.Adj x.val z.val.val}=N.card := Fintype.card_subtype _
  rw [outside] at lower
  by_cases existsZ : ∃ z : Z,z≠b ∧ z≠c ∧ G.Adj (Q.vertex i) z.val.val
  · exact Or.inl existsZ
  right
  push Not at existsZ
  have empty : N=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    have hit := (Finset.mem_filter.mp member).2
    by_cases sameB : z=b
    · exact avoidB (by simpa [sameB,x] using hit)
    by_cases sameC : z=c
    · exact avoidC (by simpa [sameC,x] using hit)
    exact existsZ z sameB sameC (by simpa only [x] using hit)
  rw [empty,Finset.card_empty] at lower

  let T := (Finset.univ : Finset (Core q)).filter (fun j=> G.Adj (Q.vertex i) (Q.vertex j))
  have amount : contacts Q x.val=T.card := Fintype.card_subtype _
  have many : 5≤T.card := by omega
  by_cases complete : ∀ j : Core q,j≠i → G.Adj (Q.vertex i) (Q.vertex j)
  · exact ⟨i,fun j neq _=>complete j neq⟩
  push Not at complete
  obtain ⟨d,ne,miss⟩ := complete
  let A := ((Finset.univ : Finset (Core q)).erase i).erase d
  have subset : T ⊆ A := by
    intro j hj
    have hit := (Finset.mem_filter.mp hj).2
    exact Finset.mem_erase.mpr ⟨fun e=>miss (e ▸ hit),Finset.mem_erase.mpr
      ⟨fun e=>G.irrefl (e ▸ hit),Finset.mem_univ _⟩⟩
  have size : A.card≤5 := by
    have sub : d∈(Finset.univ : Finset (Core q)).erase i :=
      Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
    unfold A
    rw [Finset.card_erase_of_mem sub,Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ,Fintype.card_fin]
    omega
  have equal := Finset.eq_of_subset_of_card_le subset (size.trans many)
  refine ⟨d,?_⟩
  intro j ji jd
  have hj : j∈T := equal.symm ▸ Finset.mem_erase.mpr
    ⟨jd,Finset.mem_erase.mpr ⟨ji,Finset.mem_univ _⟩⟩
  exact (Finset.mem_filter.mp hj).2

theorem neighbor {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 14≤δ) (roof : p≤17)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (b c : Exterior P Q apart)
    (B : Finset (Core q)) (toB : ∀ i, i∈B ↔ G.Adj (Q.vertex i) b.val.val) (cap : B.card≤4) :
    (∃ z : Exterior P Q apart,z≠b ∧ z≠c ∧ G.Adj b.val.val z.val.val) ∨
    (B.card=4 ∧ G.Adj b.val.val c.val.val) := by
  classical
  let Z := Exterior P Q apart
  let N := (Finset.univ : Finset Z).filter (fun z=>G.Adj b.val.val z.val.val)
  have main := BicycleLengthBound.contacts_sparse G P standard b.val.val b.val.property
  have lower := minimum b.val.val
  rw [ShortWindowDetours.two_path_degree_split G P Q apart b.val,
    exterior_rows G P Q apart (fun _=>b.val) 0] at lower
  have outside : Fintype.card {z : Z // G.Adj b.val.val z.val.val}=N.card := Fintype.card_subtype _
  rw [outside] at lower
  have amount : contacts Q b.val.val=B.card := by
    change Fintype.card {a : Core q // G.Adj b.val.val (Q.vertex a)}=B.card
    rw [←Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun a=>⟨a.val,(toB _).mpr a.property.symm⟩
        invFun := fun a=>⟨a.val,((toB _).mp a.property).symm⟩
        left_inv := fun _=>rfl
        right_inv := fun _=>rfl }
  by_cases found : ∃ z : Z,z≠b ∧ z≠c ∧ G.Adj b.val.val z.val.val
  · exact Or.inl found
  right
  push Not at found
  have singleton (z : Z) (mem : z∈N) : z=c := by
    have hit := (Finset.mem_filter.mp mem).2
    by_contra ne
    exact found z (fun same=>G.irrefl (same ▸ hit)) ne hit
  have limit : N.card≤1 := by
    have sub : N⊆{c} := fun z hz=>Finset.mem_singleton.mpr (singleton z hz)
    simpa using Finset.card_le_card sub
  obtain ⟨z,mem⟩ := Finset.card_pos.mp (show 0<N.card by omega)
  have same := singleton z mem
  subst z
  exact ⟨by omega,(Finset.mem_filter.mp mem).2⟩

theorem exclude {V : Type u} [Fintype V] {p q δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 14≤δ) (credit : 20≤δ+surplus) (heavy : 34≤2*δ+surplus)
    (orderLarge : 32≤Fintype.card V) (long : 14≤p) (roof : p≤17) (small : q≤6)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (B C : Finset (Core q)) (toB : ∀ i, i∈B ↔ G.Adj (Q.vertex i) b.val.val)
    (toC : ∀ i, i∈C ↔ G.Adj (Q.vertex i) c.val.val) (result : Certificate B C) : False := by
  classical
  let Z := Exterior P Q apart
  have enough : 3≤Fintype.card Z := by
    have sum := split_order G P Q apart
    change Fintype.card V=p+q+2+Fintype.card Z at sum
    omega
  obtain ⟨aux,auxB,auxC⟩ : ∃ z : Z,z≠b ∧ z≠c := by
    by_contra! absent
    have included : (Finset.univ : Finset Z) ⊆ {b,c} := by
      intro z _
      simp only [Finset.mem_insert,Finset.mem_singleton]
      by_contra! no
      exact no.2 (absent z no.1)
    have size := Finset.card_le_card included
    rw [Finset.card_univ] at size
    have cardPair : ({b,c} : Finset Z).card=2 := by simp [different]
    omega

  have useTree (z : Z) (zb : z≠b) (zc : z≠c) (zbHit : G.Adj b.val.val z.val.val)
      (s : Option (Core q × Core q))
      (hs : ∀ i j,ray (base B C s) i j=true → G.Adj (Q.vertex i) (Q.vertex j))
      (t : Tree q) (ht : t.test (base B C s)=true) : False := by
    refine excludeUsing G minimum margin stock credit heavy long roof P Q apart standard detour
      b c z different zb zc (base B C s) toB toC (by intro _ eq; cases eq) hs ?_ t ht
    constructor
    · intro e he
      have same : e=tagEdge q 0 2 := List.mem_singleton.mp he
      subst e
      simpa [tagEdge,model,tagsOf] using zbHit
    exact fun _ h=>by cases h
  obtain ⟨entry,h⟩ := result
  cases entry with
  | direct r =>
    exact excludeUsing G minimum margin stock credit heavy long roof P Q apart standard detour
      b c aux different auxB auxC ⟨B,C,none,none,[],[]⟩ toB toC (by intro _ eq; cases eq)
      (by simp [ray]) (by simp [Fits]) (.leaf (.direct r))
      (decide_eq_true (show Direct ⟨B,C,none,none,[],[]⟩ r from h))
  | basic t r =>
    unfold Checks at h
    rcases neighbor G minimum stock roof P Q apart standard b c B toB h.1 with ⟨z,zb,zc,hz⟩|⟨four,bc⟩
    · exact useTree z zb zc hz none (by simp [ray,base]) t h.2.2
    have pay := h.2.1.resolve_left (by omega)
    refine excludeUsing G minimum margin stock credit heavy long roof P Q apart standard detour
      b c aux different auxB auxC ⟨B,C,none,none,[tagEdge q 0 1],[]⟩ toB toC (by intro _ eq; cases eq)
      (by simp [ray]) ?_ (.leaf (.direct r)) (decide_eq_true pay)
    constructor
    · intro e he
      have same : e=tagEdge q 0 1 := List.mem_singleton.mp he
      subst e
      simpa [tagEdge,model,tagsOf] using bc
    exact fun _ h'=>by cases h'
  | hard a t stars =>
    unfold Checks at h
    obtain ⟨few,notB,notC,first,later⟩ := h
    rcases anchor_or_almost G minimum stock roof small P Q apart standard b c a
        (fun e=>notB ((toB a).mpr e)) (fun e=>notC ((toC a).mpr e)) with ⟨z,zb,zc,za⟩|⟨d,star⟩
    · refine excludeUsing G minimum margin stock credit heavy long roof P Q apart standard detour
        b c z different zb zc ⟨B,C,some a,none,[],[]⟩ toB toC ?_ (by simp [ray]) (by simp [Fits]) t first
      intro i hi
      have same : i=a := Option.some.inj hi
      exact same.symm ▸ za
    rcases neighbor G minimum stock roof P Q apart standard b c B toB (by omega) with ⟨z,zb,zc,hz⟩|⟨four,_⟩
    · apply useTree z zb zc hz (some (a,d)) _ (stars d) (later d)
      intro i j hij
      simp only [ray,base,decide_eq_true_eq] at hij
      rcases hij with ⟨rfl,ji,jd⟩
      exact star j ji jd
    omega

#print axioms exclude
end Erdos556External.C20WeakDetourExclusion
