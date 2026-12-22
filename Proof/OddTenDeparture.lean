module
import all C13ThetaKernel

namespace Erdos556External.OddTenGate
open OddOneGate
open SimpleGraph RootedEndRegion
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

private theorem inner_degree {V : Type u} [Fintype V] {G : SimpleGraph V} {far : V}
    (R : Region G far) (x : R.territory) (inside : x.val∈R.interior) :
    degree G.Adj x.val=degree (G.induce R.territory).Adj x := by
  classical
  let lift (y : V) (adj : G.Adj x.val y) : R.territory :=
    ⟨y,by
      rcases R.boundary x.val inside y adj with interior|gate
      · exact Set.mem_insert_of_mem _ interior
      · exact Set.mem_insert_iff.2 (Or.inl gate)⟩
  let equivalence : {y : V // G.Adj x.val y} ≃ {y : R.territory // (G.induce R.territory).Adj x y} :=
    ⟨fun y => ⟨lift y.val y.property,y.property⟩,
      fun y => ⟨y.val.val,y.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact Fintype.card_congr equivalence

private theorem degree_lt_order {V : Type u} [Fintype V] (G : SimpleGraph V) (v : V) :
    degree G.Adj v<Fintype.card V := by
  classical
  rw [TwoPathExtension.degree]
  have eq : Fintype.card {w // G.Adj v w}=G.degree v := by
    rw [←card_neighborSet_eq_degree]
    exact (@Nat.card_eq_fintype_card _ _).symm.trans (@Nat.card_eq_fintype_card _ _)
  rw [eq];exact G.degree_lt_card_verts v

private theorem sameCard {α : Type u} (left right : Fintype α) :
    @Fintype.card α left = @Fintype.card α right :=
  (@Nat.card_eq_fintype_card α left).symm.trans (@Nat.card_eq_fintype_card α right)

private theorem lift {V : Type u} (G : SimpleGraph V) (S : Set V)
    (closed : ∀ x∈S,∀ y,G.Adj x y→y∈S)
    {a b} (w : G.Walk a b) (ha : a∈S) (hb : b∈S) :
    (G.induce S).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction w with
  | nil => exact ⟨.nil⟩
  | @cons a y b e w ih =>
    obtain ⟨r⟩:=ih (closed a ha y e) hb
    exact ⟨.cons (show (G.induce S).Adj ⟨a,ha⟩ ⟨y,closed a ha y e⟩ from e) r⟩

private theorem chosen {V : Type u} [Fintype V] (G : SimpleGraph V)
    (a : V) (minimum : ∀ v,9≤degree G.Adj v) :
    ∃ S : Set V, (G.induce S).Connected ∧ ∀ v,9≤degree (G.induce S).Adj v := by
  classical
  let S:={v | G.Reachable a v}
  have closed (x) (hx : x∈S) (y) (e : G.Adj x y) : y∈S :=
    Reachable.trans hx e.reachable
  have here : a∈S:=⟨.nil⟩
  let : Nonempty S:=⟨⟨a,here⟩⟩
  refine ⟨S,⟨?_⟩,?_⟩
  · intro x y
    obtain ⟨w⟩:=Reachable.trans (Reachable.symm (show G.Reachable a x.val from x.property)) y.property
    exact lift G S closed w x.property y.property
  intro v
  let f : {w // G.Adj v.val w} → {w // (G.induce S).Adj v w} :=
    fun w=>⟨⟨w.val,closed _ v.property _ w.property⟩,w.property⟩
  have inj : Function.Injective f:=fun _ _ eq=>Subtype.ext (congrArg (fun w=>w.val.val) eq)
  have count:=Fintype.card_le_of_injective f inj
  exact (minimum v.val).trans ((sameCard _ _).trans_le (count.trans_eq (sameCard _ _)))

def Safe {V : Type u} (G : SimpleGraph V) (B : Finset V) :=
  ∀ x∈B, ∀ y∈B, x≠y → ∃ w : G.Walk x y,
    w.IsPath ∧ 4≤w.length ∧ ∀ z∈w.support,z∈B

theorem support {V W : Type u} [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (f : H →g G) (inj : Function.Injective f)
    (point : W) (minimum : ∀ v,9≤degree H.Adj v) :
    ∃ B : Finset V,10≤B.card ∧ (∀ x∈B,∃ a,f a=x) ∧ Safe G B := by
  classical
  obtain ⟨S,connected,stock⟩:=chosen H point minimum
  let F:=H.induce S
  obtain ⟨far⟩:=connected.nonempty
  have other : ∃ a : S,a≠far := by
    have high := (stock far).trans_lt (degree_lt_order F far)
    have count : ({far} : Set S).ncard<(Set.univ : Set S).ncard := by
      rw [Set.ncard_singleton,Set.ncard_univ,Nat.card_eq_fintype_card];omega
    obtain ⟨a,_,apart⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard count
    exact ⟨a,apart⟩
  obtain ⟨E⟩:=RootedEndRegion.recruit F far connected other
  let R:=E.toRegion
  let J:=F.induce R.territory
  let b : R.territory:=⟨R.gate,Set.mem_insert _ _⟩
  have degreeJ (v : R.territory) (ne : v≠b) : 9≤degree J.Adj v := by
    have inner := (Set.mem_insert_iff.mp v.property).resolve_left (fun e=>ne (Subtype.ext e))
    exact (stock v.val).trans_eq ((inner_degree R v inner).trans (sameCard _ _))
  obtain ⟨t,ht⟩:=R.nonempty
  let a : R.territory := ⟨t,Set.mem_insert_of_mem _ ht⟩
  have distinct : a≠b := fun h=>R.gateOut ((show t=R.gate from congrArg Subtype.val h) ▸ ht)
  have size := (degreeJ a distinct).trans_lt (degree_lt_order J a)
  let m : J →g G := ⟨fun v=>f v.val.val,fun h=>f.map_adj h⟩
  have one : Function.Injective m := fun _ _ e=>Subtype.ext (Subtype.ext (inj e))
  let B:=Finset.univ.image m
  refine ⟨B,by simp only [B,Finset.card_image_of_injective _ one,Finset.card_univ];rw [Fintype.card_eq_nat_card] at size ⊢;omega,?_,?_⟩
  · intro x hx
    obtain ⟨v,_,h⟩:=Finset.mem_image.mp hx
    exact ⟨v.val.val,h⟩
  intro x hx y hy ne
  obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hy
  obtain ⟨q,simple,long⟩:=rooted J E.robust b (show u≠v from fun e=>ne (congrArg m e)) (target:=4) (fun v h=>(show 5≤9 by decide).trans (degreeJ v h))
  refine ⟨q.map m,(Walk.isPath_map_iff_of_injective (f:=m) one).mpr simple,
    by simpa using long,?_⟩
  intro z hz
  rw [Walk.support_map] at hz
  obtain ⟨v,_,rfl⟩:=List.mem_map.mp hz
  exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩

#print axioms support
end Erdos556External.OddTenGate


namespace Erdos556External.OddTenDeparture
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension OddTenGate
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

variable (paint : Nat → Nat → Fin 9)

def twin (p i j : Nat) : Bool :=
  (paint p i == paint p j) || (paint p (p-j) == paint p (p-i))

def Gap (p i j : Nat) :=
  p=3 ∧ i+3=j ∨ (4≤p ∧ p≤7 ∧ i+4=j) ∨
  (8≤p ∧ p≤9 ∧ i+5=j) ∨ (10≤p ∧ p≤11 ∧ (i+2=j ∨ i+4=j)) ∨
  (12≤p ∧ i<j ∧ twin paint p i j=true)

theorem gap_flip {p i j : Nat} (hi : i≤p) (hj : j≤p) (gap : Gap paint p i j) :
    i<j ∧ Gap paint p (p-j) (p-i) := by
  unfold Gap at gap ⊢
  have eq : twin paint p (p-j) (p-i) = twin paint p i j := by
    unfold twin
    rw [show p-(p-j)=j by omega,show p-(p-i)=i by omega,Bool.or_comm]
  rw [eq]
  rcases gap with a|a|a|a|⟨large,lt,same⟩
  · exact ⟨by omega,Or.inl (by omega)⟩
  · exact ⟨by omega,Or.inr (Or.inl (by omega))⟩
  · exact ⟨by omega,Or.inr (Or.inr (Or.inl (by omega)))⟩
  · exact ⟨by omega,Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩
  exact ⟨lt,Or.inr (Or.inr (Or.inr (Or.inr ⟨large,by omega,same⟩)))⟩

private theorem low {p : Nat} (roof : p≤11)
    (f : Fin 6 → Fin (p+1)) (inj : Function.Injective f) :
    ∃ i j,(f i).val+2=(f j).val ∨ (f i).val+4=(f j).val := by
  let g (i : Fin 6) : Fin 4:=⟨(if (f i).val≤5 then 0 else 2)+(f i).val%2,by split<;>omega⟩
  have bad : ¬Function.Injective g := fun h=>by
    have impossible:=Fintype.card_le_of_injective g h
    simp at impossible
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,same,diff⟩:=bad
  have equal := congrArg Fin.val same
  dsimp [g] at equal
  have uneven : (f i).val≠(f j).val:=fun e=>diff (inj (Fin.ext e))
  by_cases small : (f i).val<(f j).val
  · exact ⟨i,j,by split_ifs at equal<;>omega⟩
  exact ⟨j,i,by split_ifs at equal<;>omega⟩

private theorem modular {p : Nat}
    (f : Fin 10 → Fin (p+1)) (inj : Function.Injective f) :
    ∃ i j,(f i).val<(f j).val ∧ twin paint p (f i).val (f j).val=true := by
  let g (i : Fin 10) : Fin 9 := paint p (f i).val
  have bad : ¬Function.Injective g := fun h=>by
    have impossible:=Fintype.card_le_of_injective g h
    simp at impossible
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,same,diff⟩:=bad
  have equal : paint p (f i).val=paint p (f j).val := same
  have uneven : (f i).val≠(f j).val:=fun e=>diff (inj (Fin.ext e))
  by_cases small : (f i).val<(f j).val
  · exact ⟨i,j,small,by simp [twin,equal]⟩
  exact ⟨j,i,by omega,by simp [twin,equal]⟩

def width (p : Nat) := if p=3 then 3 else if p≤7 then 4 else if p≤11 then 5 else 9

theorem select {p : Nat} (lo : 3≤p) (hi : p≤28)
    (f : Fin (width p+1)→Fin (p+1)) (unique : Function.Injective f) :
    ∃ i j,Gap paint p (f i).val (f j).val := by
  by_cases full : 10≤p
  · by_cases last : p≤11
    · have norm : width p+1=6 := by unfold width;split_ifs<;>omega
      have selectFull : ∀ n, n=6 → ∀ f : Fin n→Fin (p+1),Function.Injective f →
          ∃ i j,Gap paint p (f i).val (f j).val := by
        rintro _ rfl f hf
        obtain ⟨i,j,h⟩:=low last f hf
        exact ⟨i,j,Or.inr (Or.inr (Or.inr (Or.inl ⟨full,last,h⟩)))⟩
      exact selectFull _ norm f unique
    have norm : width p+1=10 := by unfold width;split_ifs<;>omega
    have selectFull : ∀ n, n=10 → ∀ f : Fin n→Fin (p+1),Function.Injective f →
        ∃ i j,Gap paint p (f i).val (f j).val := by
      rintro _ rfl f hf
      obtain ⟨i,j,h⟩:=modular paint f hf
      exact ⟨i,j,Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,h⟩)))⟩
    exact selectFull _ norm f unique
  have fits : p<2*width p := by unfold width;split_ifs <;>omega
  obtain ⟨i,j,h⟩:=C16DepartureSeven.separated fits f unique
  refine ⟨i,j,?_⟩
  unfold width at h
  unfold Gap
  split_ifs at h <;>omega

theorem route_from_safe_support {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (connected : ∀ S : Set V, S.ncard<width p+1 → (G.induce Sᶜ).Connected)
    (P : Path G.Adj (p+1)) (B : Finset V) (outside : ∀ k,P.vertex k∉B)
    (safe : Safe G B) 
    (arrive : width p+1≤B.card) (room : 3≤p)
    (roof : p≤28) :
    ∃ i j : Fin (p+1), Gap paint p i.val j.val ∧
      ∃ q : Nat,4≤q ∧ ∃ Q : Path G.Adj (q+1),
        (∀ a b,P.vertex a≠Q.vertex b) ∧
        G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) ∧
        G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j) := by
  classical
  let A : Finset V := Finset.univ.image P.vertex
  have sizeA : A.card=p+1 := by
    simp only [A,Finset.card_image_of_injective _ P.injective,Finset.card_univ,Fintype.card_fin]
  let d := width p+1
  obtain ⟨a,b,injectA,injectB,length,paths,valid,disjoint⟩ :=
    RoutePathTransport.recruit_indexed G d (fun S small=>connected S (by exact small))
      A B (by rw [sizeA];unfold d width;split_ifs<;>omega) arrive
  have onP (r : Fin d) : ∃ i : Fin (p+1),P.vertex i=a r := by
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp (valid r).1
    exact ⟨i,same⟩
  let f : Fin d → Fin (p+1) := fun r=>Classical.choose (onP r)
  have realizes (r : Fin d) : P.vertex (f r)=a r := Classical.choose_spec (onP r)
  have injF : Function.Injective f := by
    intro r s same
    apply injectA
    exact (realizes r).symm.trans ((congrArg P.vertex same).trans (realizes s))
  obtain ⟨i,j,gap⟩ := select paint room roof f injF
  have different : i≠j := by intro same;subst j;unfold Gap at gap;omega
  obtain ⟨walk,simple,qLong,inside⟩ := safe (b i) (valid i).2.1 (b j) (valid j).2.1
    (fun same=>different (injectB same))
  let q := walk.length
  let Q : Path G.Adj (q+1) := RoutePathTransport.toIndexed walk simple
  have startQ : Q.vertex ⟨0,by omega⟩=b i := walk.getVert_zero
  have endQ : Q.vertex ⟨q,by omega⟩=b j := walk.getVert_length
  have contained (t : Fin (q+1)) : Q.vertex t∈B :=
    inside _ (walk.getVert_mem_support _)
  have apart (r : Fin (p+1)) (s : Fin (q+1)) : P.vertex r≠Q.vertex s :=
    fun same=>outside r (same.symm ▸ contained s)
  have cleanP (r : Fin d) (t : Fin (length r+1)) (s : Fin (p+1))
      (same : (paths r).vertex t=P.vertex s) : (paths r).vertex t=P.vertex (f r) := by
    have member : (paths r).vertex t∈A := by
      rw [same]
      exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
    exact ((valid r).2.2.2.2.1 t member).trans (realizes r).symm
  have cleanFirst (t : Fin (length i+1)) (s : Fin (q+1))
      (same : (paths i).vertex t=Q.vertex s) : (paths i).vertex t=Q.vertex ⟨0,by omega⟩ :=
    ((valid i).2.2.2.2.2 t (same.symm ▸ contained s)).trans startQ.symm
  have cleanLast (t : Fin (length j+1)) (s : Fin (q+1))
      (same : (paths j).vertex t=Q.vertex s) : (paths j).vertex t=Q.vertex ⟨q,by omega⟩ :=
    ((valid j).2.2.2.2.2 t (same.symm ▸ contained s)).trans endQ.symm
  obtain ⟨n,routeLong,R,cross,enter,leave⟩ := OddFourRoutes.from_two_routes
    (fun _ _ edge=>edge.symm) P Q apart (f i) (f j) ⟨0,by omega⟩ ⟨q,by omega⟩
    (paths i) (paths j) ((valid i).2.2.1.trans (realizes i).symm)
    ((valid i).2.2.2.1.trans startQ.symm) ((valid j).2.2.1.trans (realizes j).symm)
    ((valid j).2.2.2.1.trans endQ.symm) (cleanP i) (cleanP j)
    cleanFirst cleanLast (disjoint i j different) (Or.inl (by simpa using qLong))
  exact ⟨f i,f j,gap,n,routeLong,R,cross,enter,leave⟩



theorem route {V : Type u} [Fintype V] {p δ : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (minimum : ∀ v,δ≤degree G.Adj v) (absent : ¬Extends P)
    (network : ∀ D : Set V,D.ncard<10 → (G.induce Dᶜ).Connected)
    (_stock : 15≤δ) (long : 3≤p) (roof : p≤28) (last : p+5≤4*(δ-9)) :
    (∃ i j : Fin (p+1),Gap paint p i.val j.val ∧
      ∃ q : Nat,4≤q ∧ ∃ Q : Path G.Adj (q+1),(∀ a b,P.vertex a≠Q.vertex b) ∧
      G.Adj (P.vertex i) (Q.vertex 0) ∧ G.Adj (Q.vertex (Fin.last q)) (P.vertex j)) ∨
    (∀ v : Outside P,Nat.card {z : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v z}≤2) := by
  classical
  rcases C38ExteriorThreshold5.high_core_or_small_components (threshold:=10)
      G minimum P (by omega) absent with ⟨⟨point⟩,high⟩|small
  · let X:=EvenExteriorThreshold.High P 10
    let H:=(GraphPathComponents.outsideGraph G P).induce X
    let f : H →g G := ⟨fun v=>v.val.val,fun h=>h⟩
    obtain ⟨B,large,members,safe⟩:=support G H f
      (fun _ _ h=>Subtype.ext (Subtype.ext h)) point high
    apply Or.inl
    apply route_from_safe_support paint G (fun S h=>network S (by unfold width at h;split_ifs at h<;>omega))
      P B _ safe (by unfold width;split_ifs<;>omega) long roof
    intro k member
    obtain ⟨z,same⟩:=members _ member
    exact z.val.property k same.symm
  exact Or.inr small

#print axioms route
end Erdos556External.OddTenDeparture

#print axioms Erdos556External.OddTenDeparture.gap_flip
