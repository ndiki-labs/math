module
import all C13NineteenColourFrontier
import all Erdos556External.HamiltonConnectedOre

/-! Christian Hissibini, private. The last use of stability in the
bicolour order-19 proof of C13-BLOCK36-BRIDGES. The two actual block
orders use the same prescribed Hamilton path on a near-clique. -/
namespace Erdos556External.C13StableClosesNineteen

open RamseyC9
open C13LongChordHole (isEdge)
open Erdos556 (MonochromaticCycle)
set_option autoImplicit false

private theorem erase_budget {V : Type*} [DecidableEq V] (S : Finset V) (x : V) :
    S.card≤(S.erase x).card+1 := by
  by_cases mem : x∈S
  · rw [Finset.card_erase_add_one mem]
  rw [Finset.erase_eq_of_notMem mem]
  omega

private theorem two_vertices {V : Type*} [DecidableEq V] (S : Finset V) (size : 2≤S.card) :
    ∃ u∈S,∃ v∈S,u≠v := by
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  have remain := erase_budget S u
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(S.erase u).card by omega)
  exact ⟨u,hu,v,(Finset.mem_erase.mp hv).2,(Finset.mem_erase.mp hv).1.symm⟩

private theorem hamilton_path {n d : Nat} (G : Graph n) (S : Finset (Fin n))
    (size : S.card=d+1) (long : 7≤S.card) (a b x y : Fin n)
    (hx : x∈S) (hy : y∈S) (ne : x≠y)
    (near : ∀ u∈S,∀ v∈S,u≠v→¬isEdge a b u v→G.Adj u v) :
    ∃ P : G.SimplePath d x y,∀ i,P.vertex i∈S := by
  classical
  let V := ↥(S : Set (Fin n))
  let J : SimpleGraph V :=
    { Adj := fun u v=>G.Adj u.val v.val
      symm := ⟨fun _ _ h=>G.symmetric h⟩
      loopless := ⟨fun u h=>G.loopless u.val h⟩ }
  have card : Fintype.card V=d+1 := by simpa [V] using size
  have room : 2≤Fintype.card V := by omega
  have enough (u : V) : Fintype.card V≤J.degree u+3 := by
    let ok := (((Finset.univ : Finset V).erase u).filter
      (fun v=>v.val≠a)).filter (fun v=>v.val≠b)
    have cut (c : Fin n) (T : Finset V) :
        T.card≤(T.filter (fun v=>v.val≠c)).card+1 := by
      by_cases present : ∃ w∈T,w.val=c
      · obtain ⟨w,mem,eq⟩ := present
        have same : T.filter (fun v=>v.val≠c)=T.erase w := by
          ext v
          simp only [Finset.mem_filter,Finset.mem_erase]
          rw [←eq]
          exact ⟨fun ⟨hv,h⟩=>⟨fun same=>h (congrArg Subtype.val same),hv⟩,
            fun ⟨h,hv⟩=>⟨hv,fun same=>h (Subtype.ext same)⟩⟩
        rw [same]
        exact erase_budget T w
      have same : T.filter (fun v=>v.val≠c)=T := Finset.filter_true_of_mem
        (fun w mem=>fun eq=>present ⟨w,mem,eq⟩)
      rw [same]
      omega
    have t := erase_budget (Finset.univ : Finset V) u
    rw [Finset.card_univ] at t
    have aCut := cut a ((Finset.univ : Finset V).erase u)
    have bCut := cut b (((Finset.univ : Finset V).erase u).filter (fun v=>v.val≠a))
    change _≤ok.card+1 at bCut
    have sub : ok⊆J.neighborFinset u := by
      intro v hv
      have two := Finset.mem_filter.mp hv
      have one := Finset.mem_filter.mp two.1
      have noU := (Finset.mem_erase.mp one.1).1
      exact (J.mem_neighborFinset u v).mpr (near u.val u.property v.val v.property
        (fun eq=>noU (Subtype.ext eq.symm))
        (fun hole=>hole.elim (fun h=>two.2 h.2.symm) (fun h=>one.2 h.1.symm)))
    have paid := Finset.card_le_card sub
    rw [J.card_neighborFinset_eq_degree u] at paid
    omega
  obtain ⟨P⟩ := Erdos556External.HamiltonConnectedOre.prescribed J room
    (⟨x,hx⟩ : V) (⟨y,hy⟩ : V) (fun same=>ne (congrArg Subtype.val same)) (by
      intro u v _ _
      have left := enough u
      have right := enough v
      omega)
  let f := finCongr card.symm
  let labels (i : Fin (d+1)) : Fin n := (P.vertex (f i)).val
  refine ⟨⟨labels,?_,?_,?_,?_⟩,fun i=>(P.vertex (f i)).property⟩
  · intro i j eq
    exact f.injective (P.vertex.injective (Subtype.ext eq))
  · change (P.vertex ⟨0,by omega⟩).val=x
    exact congrArg Subtype.val P.starts
  · have last : f (Fin.last d)=⟨Fintype.card V-1,by omega⟩ := by
      apply Fin.ext
      change d=Fintype.card V-1
      omega
    simpa only [labels,last] using congrArg Subtype.val P.ends
  · intro i
    exact P.edge i.val (by have := i.isLt;omega)

private theorem close_stable (colour : Erdos556.EdgeColouring 19)
    (symm : ∀ x y,colour x y=colour y x) (red green : Fin 3) (a b : Fin 19)
    (palette : ∀ u v,u≠v → ¬isEdge a b u v → colour u v=red ∨ colour u v=green)
    (D : (colourGraph colour symm red).BlockDecomposition) (B : VertexSubset 19)
    (member : B∈D.blocks) (large : 18≤B.order)
    (S : Finset (Fin 19)) (instock : B.order-6≤S.card)
    (inside : ∀ u∈S,∃ i,B.vertex i=u)
    (independent : ∀ u∈S,∀ v∈S,u≠v → colour u v≠red) :
    MonochromaticCycle 13 colour := by
  classical
  let G := colourGraph colour symm green
  have near (T : Finset (Fin 19)) (sub : T⊆S) :
      ∀ u∈T,∀ v∈T,u≠v → ¬isEdge a b u v → G.Adj u v :=
    fun u hu v hv ne free=>⟨ne,(palette u v ne free).resolve_left (independent u (sub hu) v (sub hv) ne)⟩
  have clear (T : Finset (Fin 19)) :
      ∀ u∈(T.erase a).erase b,u∈T ∧ u≠a ∧ u≠b := by
    intro u mem
    have hb := Finset.mem_erase.mp mem
    have ha := Finset.mem_erase.mp hb.2
    exact ⟨ha.2,ha.1,hb.1⟩
  by_cases full : 19≤B.order
  · obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq (show 13≤S.card by omega)
    have first := erase_budget T a
    have second := erase_budget (T.erase a) b
    obtain ⟨x,hx,y,hy,ne⟩ := two_vertices ((T.erase a).erase b) (by omega)
    obtain ⟨P,_⟩ := hamilton_path (d:=12) G T size (by omega) a b x y
      (clear T x hx).1 (clear T y hy).1 ne (near T sub)
    have finish : G.Adj y x := near T sub y (clear T y hy).1 x (clear T x hx).1 ne.symm
      (fun hole=>hole.elim (fun h=>(clear T y hy).2.1 h.1.symm)
        (fun h=>(clear T y hy).2.2 h.2.symm))
    exact ⟨P.vertex,P.injective,green,fun i=>(G.cycle_embedding_of_closed_path P finish i).2⟩
  obtain ⟨w,fresh⟩ : ∃ w : Fin 19,∀ i,B.vertex i≠w := by
    by_contra! none
    have size : 19≤B.order := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_surjective B.vertex none
    omega
  let blocked := if h : ∃ i,(colourGraph colour symm red).Adj w (B.vertex i) then
    B.vertex (Classical.choose h) else w
  have noRed (x : Fin 19) (part : x∈S) (clean : x≠blocked) :
      colour w x≠red := by
    obtain ⟨i,rfl⟩ := inside x part
    intro link
    have adj : (colourGraph colour symm red).Adj w (B.vertex i) := ⟨(fresh i).symm,link⟩
    let has : ∃ j,(colourGraph colour symm red).Adj w (B.vertex j) := ⟨i,adj⟩
    have eq := D.outside_attachment B member w fresh i (Classical.choose has) adj (Classical.choose_spec has)
    exact clean (by simpa [blocked,has] using congrArg B.vertex eq)
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq (show 12≤S.card by omega)
  have first := erase_budget T a
  have second := erase_budget (T.erase a) b
  have third := erase_budget ((T.erase a).erase b) blocked
  obtain ⟨x,hx,y,hy,ne⟩ := two_vertices (((T.erase a).erase b).erase blocked) (by omega)
  have link (u : Fin 19) (hu : u∈((T.erase a).erase b).erase blocked) :
      u∈T ∧ G.Adj w u := by
    have c := Finset.mem_erase.mp hu
    have data := clear T u c.2
    obtain ⟨i,eq⟩ := inside u (sub data.1)
    have different : w≠u := fun e=>fresh i (eq.trans e.symm)
    have free : ¬isEdge a b w u := fun h=>h.elim (fun e=>data.2.2 e.2.symm)
      (fun e=>data.2.1 e.1.symm)
    exact ⟨data.1,different,(palette w u different free).resolve_left (noRed u (sub data.1) c.1)⟩
  obtain ⟨P,covered⟩ := hamilton_path (d:=11) G T size (by omega) a b x y
    (link x hx).1 (link y hy).1 ne (near T sub)
  let Q := P.snoc w (fun i eq=>by
    obtain ⟨j,part⟩ := inside (P.vertex i) (sub (covered i))
    exact fresh j (part.trans eq)) (G.symmetric (link y hy).2)
  exact ⟨Q.vertex,Q.injective,green,fun i=>(G.cycle_embedding_of_closed_path Q (link x hx).2 i).2⟩

/-- The exact remaining stability input, specialized to the actual two
block orders. This is the odd k=13 consequence of FKL Theorem 2.3. -/
def Stability : Prop := ∀ s : Nat,18≤s → s≤19 → ∀ H : Graph s,
  H.IsTwoConnected → 66+s≤H.edgeCount → ¬H.HasCycleAtLeast 13 →
  ∃ S : Finset (Fin s),s-6≤S.card ∧ ∀ u∈S,∀ v∈S,¬H.Adj u v

theorem cycle (stable : Stability)
    (colour : Erdos556.EdgeColouring 19) (symm : ∀ u v,colour u v=colour v u)
    (red green : Fin 3) (different : red≠green) (a b : Fin 19)
    (palette : ∀ u v,u≠v → ¬isEdge a b u v → colour u v=red ∨ colour u v=green)
    (no13 : ¬MonochromaticCycle 13 colour) :
    MonochromaticCycle 14 colour := by
  classical
  by_contra no14
  obtain ⟨c,part,D,B,member,order,two,dense,short⟩ :=
    C13NineteenColourFrontier.reduce colour symm red green different a b palette no13 no14
  let label : Fin B.order↪Fin 19 := ⟨B.vertex,B.injective⟩
  obtain ⟨S,size,free⟩ := stable _ order B.order_le _ two dense short
  have supply : B.order-6≤(S.map label).card := by simpa using size
  have inside (x : Fin 19) (hx : x∈S.map label) : ∃ i,B.vertex i=x := by
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp hx
    exact ⟨i,eq⟩
  have noEdge : ∀ x∈S.map label,∀ y∈S.map label,x≠y→colour x y≠c := by
    intro x hx y hy ne edge
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    exact free i hi j hj ⟨ne,edge⟩
  rcases part with eq|eq
  · subst c
    exact no13 (close_stable colour symm red green a b palette D B member order _ supply inside noEdge)
  subst c
  exact no13 (close_stable colour symm green red a b
    (fun u v different clear=>(palette u v different clear).symm) D B member order _ supply inside noEdge)

set_option pp.fullNames true in
#check @cycle
#print axioms cycle

end Erdos556External.C13StableClosesNineteen
