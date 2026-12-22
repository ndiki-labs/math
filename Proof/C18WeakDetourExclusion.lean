module
import all C18WeakDetourTransport

namespace Erdos556External.C18WeakDetourExclusion
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open C32WeakDetourData (Core Label)
open PathDoubleSweep (contacts)
open C18WeakDetourData C18WeakDetourTransport
open scoped Classical
set_option autoImplicit false
universe u

theorem anchor_or_meets {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 12≤δ) (roof : p≤15) (small : q≤6)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (b c : Exterior P Q apart) (i : Core q)
    (D : Finset (Core q)) (large : 3≤D.card) (avoid : i∉D)
    (avoidB : ¬G.Adj (Q.vertex i) b.val.val) (avoidC : ¬G.Adj (Q.vertex i) c.val.val) :
    (∃ z : Exterior P Q apart,z≠b ∧ z≠c ∧ G.Adj (Q.vertex i) z.val.val) ∨
    (∃ j : Core q,j∈D ∧ G.Adj (Q.vertex i) (Q.vertex j)) := by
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
  have many : 4≤T.card := by omega
  by_contra! miss
  have dis : Disjoint T D :=
    Finset.disjoint_left.mpr (fun j hj dj=>miss j dj (Finset.mem_filter.mp hj).2)
  have away : i∉T∪D := by
    intro h
    rcases Finset.mem_union.mp h with t|d
    · exact G.irrefl (Finset.mem_filter.mp t).2
    exact avoid d
  have bound := Finset.card_le_univ (insert i (T∪D))
  rw [Finset.card_insert_of_notMem away, Finset.card_union_of_disjoint dis, Fintype.card_fin] at bound
  omega

theorem neighbor {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 12≤δ) (roof : p≤15)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (b c : Exterior P Q apart)
    (B : Finset (Core q)) (toB : ∀ i, i∈B ↔ G.Adj (Q.vertex i) b.val.val) (cap : B.card≤3) :
    (∃ z : Exterior P Q apart,z≠b ∧ z≠c ∧ G.Adj b.val.val z.val.val) ∨
    (B.card=3 ∧ G.Adj b.val.val c.val.val) := by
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
    (stock : 12≤δ) (credit : 17≤δ+surplus) (heavy : 31≤2*δ+surplus)
    (orderLarge : 32≤Fintype.card V) (long : 12≤p) (roof : p≤15) (small : q≤6)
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


  have run (z : Z) (zb : z≠b) (zc : z≠c) (atQ : Option (Core q)) (pos : List (Label q × Label q))
      (edge : ∀ i,some i=atQ → G.Adj (Q.vertex i) z.val.val)
      (facts : ∀ e ∈ pos, G.Adj (model Q b c z e.1) (model Q b c z e.2))
      (t : Tree q) (ht : t.test ⟨B,C,atQ,none,pos,[]⟩=true) : False := by
    exact excludeUsing G minimum margin stock credit heavy long roof P Q apart standard detour
      b c z different zb zc ⟨B,C,atQ,none,pos,[]⟩ toB toC edge (by simp [ray])
        ⟨facts,by simp⟩ t ht
  have anchor {i : Core q} {z : Z} (e : G.Adj (Q.vertex i) z.val.val)
      (j : Core q) (same : some j=some i) : G.Adj (Q.vertex j) z.val.val :=
    (Option.some.inj same).symm ▸ e
  obtain ⟨entry,h⟩ := result
  cases entry with
  | free t =>
    exact run aux auxB auxC none [] (by simp) (by simp) t h
  | basic t r =>
    unfold Checks at h
    rcases neighbor G minimum stock roof P Q apart standard b c B toB h.1 with ⟨z,zb,zc,hz⟩|⟨three,bc⟩
    · exact run z zb zc none [tagEdge q 0 2] (by simp)
        (by simpa [tagEdge,model,tagsOf] using hz) t h.2.2
    exact run aux auxB auxC none [tagEdge q 0 1] (by simp)
      (by simpa [tagEdge,model,tagsOf] using bc) r (h.2.1.resolve_left (by omega))
  | hard d =>
    unfold Checks Hard.checks at h
    obtain ⟨few,ab,ac,db,dc,l₁,n₁,l₂,n₂,initial,later⟩ := h
    rcases anchor_or_meets G minimum stock roof small P Q apart standard b c d.a d.first l₁ n₁
        (fun e=>ab ((toB d.a).mpr e)) (fun e=>ac ((toC d.a).mpr e)) with ⟨z,zb,zc,za⟩|⟨x,hx,ax⟩
    · exact run z zb zc (some d.a) [] (anchor za) (by simp) d.start initial
    have step := later x hx
    rcases neighbor G minimum stock roof P Q apart standard b c B toB (by omega) with ⟨z,zb,zc,hz⟩|⟨three,_⟩
    · by_cases eq : x=d.d
      · rw [if_pos eq] at step
        exact run z zb zc none [arc d.a x,tagEdge q 0 2] (by simp)
          (by simp [arc,tagEdge,model,tagsOf,ax,hz]) (d.reach x) step
      rw [if_neg eq] at step
      rcases anchor_or_meets G minimum stock roof small P Q apart standard b c d.d d.last l₂ n₂
          (fun e=>db ((toB d.d).mpr e)) (fun e=>dc ((toC d.d).mpr e)) with ⟨w,wb,wc,wd⟩|⟨y,hy,dy⟩
      · exact run w wb wc (some d.d) [arc d.a x] (anchor wd)
          (by simp [arc,model,ax]) (d.reach x) step.1
      exact run z zb zc none [arc d.a x,arc d.d y,tagEdge q 0 2] (by simp)
        (by simp [arc,tagEdge,model,tagsOf,ax,dy,hz]) (d.finish x y) (step.2 y hy)
    omega

#print axioms exclude
end Erdos556External.C18WeakDetourExclusion
