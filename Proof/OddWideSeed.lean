module
import all OddWideLayer
namespace Erdos556External.OddWideSeed
open Erdos556 RamseyC9 BipartiteLayerTransport ActualBipartiteLayers
open LayerRoutes OddWideLayer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {m : Nat}
variable {colour : Erdos556.EdgeColouring (8*m+1)} {blue : Fin 3}
  {sym : ∀ x y,colour x y=colour y x}

def Supply (colour : Erdos556.EdgeColouring (8*m+1)) (blue : Fin 3) (x : Fin (8*m+1))
    (L : List (Fin (8*m+1))) (d : Nat) : Prop :=
  ∃ F : Finset (Fin (8*m+1)),d≤F.card ∧ ∀ y∈F,y∈L ∧ colour x y=blue

def Strong (A : Seed colour blue 4) : Prop :=
  ∀ i,∀ x∈A.sides i,Supply colour blue x (A.sides (!i)) (m+5)

theorem mem (A : Seed colour blue 4) {i x} (hx : x∈A.sides i) : x∈pool A.sides := by
  cases i
  · exact List.mem_append_left _ hx
  exact List.mem_append_right _ hx

theorem size_le (A : Seed colour blue 4) (D : Data colour sym blue) (i) :
    (A.sides i).toFinset.card≤4*m-4 := by
  have once : (A.sides i).Nodup := by
    cases i
    · exact (List.nodup_append.mp A.once).1
    exact (List.nodup_append.mp A.once).2.1
  exact (List.toFinset_card_le _).trans (D.stable _ once (A.independent i))

theorem square (A : Seed colour blue 4) (D : Data colour sym blue) (stock : Strong A)
    (i x) (hx : x∈A.sides i) :
    ∃ u∈A.sides i,u≠x ∧ ∃ a∈A.sides (!i),∃ b∈A.sides (!i),a≠b ∧
      colour x a=blue ∧ colour u a=blue ∧ colour x b=blue ∧ colour u b=blue := by
  classical
  have hi:=D.hi
  obtain ⟨T,big,edges⟩ := stock i x hx
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1<T.card)
  have room : (T.erase a).erase b |>.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ab.symm,hb⟩),Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c,hc'⟩ := room
  obtain ⟨cb,hc''⟩ := Finset.mem_erase.mp hc'
  obtain ⟨ca,hc⟩ := Finset.mem_erase.mp hc''
  have grow (a) (ha : a∈T) :
      ∃ F : Finset (Fin (8*m+1)),m+4≤F.card ∧ F⊆(A.sides i).toFinset ∧
        ∀ z∈F,z≠x ∧ colour z a=blue := by
    obtain ⟨F,sz,links⟩ := stock _ _ (edges a ha).1
    rw [Bool.not_not] at links
    refine ⟨F.erase x,?_,?_,?_⟩
    · by_cases found : x∈F
      · rw [Finset.card_erase_of_mem found];omega
      rw [Finset.erase_eq_of_notMem found];omega
    · exact fun z hz=>List.mem_toFinset.mpr (links z (Finset.mem_erase.mp hz).2).1
    exact fun z hz=>⟨(Finset.mem_erase.mp hz).1,(sym _ _).trans (links z (Finset.mem_erase.mp hz).2).2⟩
  obtain ⟨X,xsz,xin,xx⟩ := grow a ha
  obtain ⟨Y,ysz,yin,yy⟩ := grow b hb
  obtain ⟨Z,zsz,zin,zz⟩ := grow c hc
  by_contra! ruled
  have no {a b} {M N : Finset (Fin (8*m+1))} (ha : a∈T) (hb : b∈T) (diff : a≠b)
      (subset : M⊆(A.sides i).toFinset)
      (f : ∀ z∈M,z≠x ∧ colour z a=blue) (g : ∀ z∈N,z≠x ∧ colour z b=blue) : Disjoint M N := by
    apply Finset.disjoint_left.mpr
    intro z zm zn
    exact ruled z (List.mem_toFinset.mp (subset zm)) (f _ zm).1
      a (edges _ ha).1 b (edges _ hb).1 diff (edges _ ha).2 (f _ zm).2 (edges _ hb).2 (g _ zn).2
  have xy := no ha hb ab xin xx yy
  have xz := no ha hc ca.symm xin xx zz
  have yz := no hb hc cb.symm yin yy zz
  have enough := (Finset.card_le_card (Finset.union_subset (Finset.union_subset xin yin) zin)).trans
    (size_le A D i)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨xz,yz⟩),
    Finset.card_union_of_disjoint xy] at enough
  omega

theorem chain4 {w x y z v : Fin (8*m+1)}
    (xy : colour x y=blue) (yz : colour y z=blue) (zv : colour z v=blue)
    (vw : colour v w=blue) (nodup : [x,y,z,v,w].Nodup) :
    Nonempty (Route (fun i j=>colour i j=blue) [x,y,z,v,w] 4 x w) := by
  let tail : Route (fun i j=>colour i j=blue) [w] 0 w w := {
    path:={ vertex:=fun _=>w,injective:=fun i j _=>Fin.ext (by have := i.isLt;have := j.isLt;omega), step:=by intro i;have := i.isLt; omega }
    starts:=rfl,ends:=rfl,inside:=fun _=>List.mem_singleton_self _ }
  simp only [List.nodup_cons] at nodup
  exact ⟨((((tail.prepend v nodup.2.2.2.1 vw).prepend z nodup.2.2.1 zv).prepend y
    nodup.2.1 yz).prepend x nodup.1 xy)⟩

theorem four (A : Seed colour blue 4) (D : Data colour sym blue) (stock : Strong A)
    (i x) (hx : x∈A.sides i) (w) (outside : w∉pool A.sides)
    (many : Supply colour blue w (A.sides (!i)) (price m A.order+1)) :
    Nonempty (Route (fun i j=>colour i j=blue) (w::pool A.sides) 4 w x) := by
  obtain ⟨u,hu,ne,a,ha,b,hb,diff,xa,ua,xb,ub⟩ := square A D stock i x hx
  obtain ⟨F,fs,f⟩ := stock i u hu
  obtain ⟨W,ws,g⟩ := many
  have sub := Finset.card_le_card (show F∪W ⊆ (A.sides (!i)).toFinset by
    intro z hz
    apply List.mem_toFinset.mpr
    exact (Finset.mem_union.mp hz).elim (fun h=>(f _ h).1) (fun h=>(g _ h).1))
  have cap := sub.trans (size_le A D _)
  obtain ⟨Y,ys,yg⟩ := stock _ _ ha
  rw [Bool.not_not] at yg
  have low := (Finset.card_le_card (show Y⊆(A.sides i).toFinset from
    fun _ hy=>List.mem_toFinset.mpr (yg _ hy).1)).trans (List.toFinset_card_le _)
  have bound := sub.trans (List.toFinset_card_le _)
  have total : (A.sides i).length+(A.sides (!i)).length=A.order := by
    unfold Seed.order pool
    rw [List.length_append]
    cases i <;>simp [Nat.add_comm]
  unfold price at ws
  have eq := Finset.card_union_add_card_inter F W
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0<(F∩W).card)
  obtain ⟨vin,uv⟩ := f v (Finset.mem_inter.mp hv).1
  have wv := (g v (Finset.mem_inter.mp hv).2).2
  obtain ⟨z,zin,vz,uz,xz⟩ : ∃ z∈A.sides (!i),v≠z ∧ colour u z=blue ∧ colour x z=blue := by
    by_cases e : v=a
    · exact ⟨b,hb,e.symm ▸ diff,ub,xb⟩
    exact ⟨a,ha,e,ua,xa⟩
  have apart (x) (hx : x∈pool A.sides) : w≠x := fun e=>outside (e.symm ▸ hx)
  have nd : [w,v,u,z,x].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
    exact ⟨⟨apart _ (mem A vin),apart _ (mem A hu),apart _ (mem A zin),apart _ (mem A hx)⟩,
      ⟨(A.apart i _ hu _ vin).symm,vz,(A.apart i _ hx _ vin).symm⟩,
      ⟨A.apart i _ hu _ zin,ne⟩,⟨(A.apart i _ hx _ zin).symm,id⟩⟩
  obtain ⟨P⟩ := chain4 wv ((sym _ _).trans uv) uz ((sym _ _).trans xz) nd
  refine ⟨P.widen ?_⟩
  intro v' him
  simp only [List.mem_cons,List.not_mem_nil,or_false] at him
  rcases him with rfl|rfl|rfl|rfl|rfl
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (mem A vin)
  · exact List.mem_cons_of_mem _ (mem A hu)
  · exact List.mem_cons_of_mem _ (mem A zin)
  exact List.mem_cons_of_mem _ (mem A hx)

theorem entrance (A : Seed colour blue 4) (D : Data colour sym blue) (stock : Strong A)
    (i w) (outside : w∉pool A.sides) (many : Supply colour blue w (A.sides (!i)) (price m A.order+1))
    (j x) (hx : x∈A.sides j) (k : Nat) (low : 4≤k) (high : k≤2*m-1) (p : parity i j k) :
    Nonempty (Route (fun i j=>colour i j=blue) (w::pool A.sides) k w x) := by
  by_cases eq : k=4
  · subst k
    have same : i=j := by
      by_contra ne
      rw [parity,ite_eq_right ne] at p;omega
    subst j
    exact four A D stock i x hx w outside many
  obtain ⟨F,sz,f⟩ := many
  unfold price at sz
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1<F.card by omega)
  obtain ⟨v,hv,vx⟩ : ∃ v∈F,v≠x := by
    by_cases same : a=x
    · exact ⟨b,hb,same ▸ ab.symm⟩
    exact ⟨a,ha,same⟩
  have par : parity (!i) j (k-1) := by
    cases i <;> cases j <;> simp [parity] at * <;> omega
  obtain ⟨R⟩ := A.paths (!i) j v (f v hv).1 x hx vx (k-1) (by omega) (by omega) par
  have grown := R.prepend w outside (f v hv).2
  rw [show k-1+1=k by omega] at grown
  exact ⟨grown⟩

theorem backwards {x y : Fin (8*m+1)} {L : List (Fin (8*m+1))} {k : Nat}
    (sym : ∀ x y,colour x y=colour y x)
    (P : Route (fun i j=>colour i j=blue) L k x y) :
    Nonempty (Route (fun i j=>colour i j=blue) L k y x) := by
  obtain ⟨Q,a,b,all⟩ := JoinAtPathEndpoint.reverse (fun x y e=>(sym y x).trans e) P.path
  refine ⟨⟨Q,a.trans P.ends,b.trans P.starts,?_⟩⟩
  intro i
  obtain ⟨j,e⟩:=all i
  rw [e]
  exact P.inside j

theorem extend (A : Seed colour blue 4) (D : Data colour sym blue) (stock : Strong A)
    (i w) (outside : w∉pool A.sides) (many : Supply colour blue w (A.sides (!i)) (price m A.order+1))
    (free : ∀ y∈A.sides i,colour w y≠blue) :
    ∃ B : Seed colour blue 4,Strong B ∧ A.order<B.order := by
  classical
  let L := fun j=> if j=i then w::A.sides j else A.sides j
  have kept (j) : A.sides j⊆L j := by
    intro y hy
    unfold L;split
    · exact List.mem_cons_of_mem _ hy
    exact hy
  have exactMem (j) (y) (hy : y∈L j) : (j=i ∧ y=w) ∨ y∈A.sides j := by
    by_cases same : j=i
    · simp only [L,ite_eq_left same,List.mem_cons] at hy
      exact hy.imp_left (fun e=>⟨same,e⟩)
    exact Or.inr (by simpa [L,same] using hy)
  have order : (pool L).Perm (w::pool A.sides) := by
    cases i
    · simp only [pool,L,Bool.true_eq_false,ite_true,ite_false,List.cons_append]
      exact List.Perm.refl _
    · simp [pool,L]
  have wide : w::pool A.sides⊆pool L := fun _ hx=>order.mem_iff.mpr hx
  have old : pool A.sides⊆pool L := fun _ hx=>wide (List.mem_cons_of_mem _ hx)
  have ind (j) (x) (hx : x∈L j) (y) (hy : y∈L j) (d : x≠y) : colour x y≠blue := by
    rcases exactMem j x hx with ⟨e,rfl⟩|x0
    · rcases exactMem j y hy with ⟨_,rfl⟩|y0
      · exact False.elim (d rfl)
      exact free _ (e ▸ y0)
    rcases exactMem j y hy with ⟨e,rfl⟩|y0
    · exact fun bad=>free x (e ▸ x0) ((sym _ x).trans bad)
    exact A.independent j x x0 y y0 d
  have paths : ExactPaths (fun x y=>colour x y=blue) L 4 (2*m-1) := by
    intro j h x hx y hy diff k low high par
    rcases exactMem j x hx with ⟨rfl,rfl⟩|x0
    · rcases exactMem h y hy with ⟨_,rfl⟩|y0
      · exact False.elim (diff rfl)
      obtain ⟨P⟩ := entrance A D stock _ _ outside many h y y0 k low high par
      exact ⟨P.widen wide⟩
    rcases exactMem h y hy with ⟨rfl,rfl⟩|y0
    · have flip : parity h j k := by cases h <;> cases j <;> simpa [parity] using par
      obtain ⟨P⟩ := entrance A D stock _ _ outside many j x x0 k low high flip
      exact backwards sym (P.widen wide)
    obtain ⟨P⟩:=A.paths j h x x0 y y0 diff k low high par
    exact ⟨P.widen old⟩
  let B : Seed colour blue 4 := ⟨L,order.nodup_iff.mpr (List.nodup_cons.mpr ⟨outside,A.once⟩),ind,paths⟩
  refine ⟨B,?_,?_⟩
  · intro j x hx
    have fan : Supply colour blue x (A.sides (!j)) (m+5) := by
      rcases exactMem j x hx with ⟨e,rfl⟩|x0
      · subst j;obtain ⟨F,sz,f⟩:=many;unfold price at sz;exact ⟨F,by omega,f⟩
      exact stock _ _ x0
    obtain ⟨F,sz,f⟩:=fan
    exact ⟨F,sz,fun v hv=>⟨kept _ (f v hv).1,(f v hv).2⟩⟩
  change (pool A.sides).length<(pool L).length
  rw [order.length_eq,List.length_cons]
  omega

theorem extend_rich (A : Seed colour blue 4) (D : Data colour sym blue) (stock : Strong A)
    (w) (fresh : w∈A.rest) (rich : price m A.order<(colourGraph colour sym blue).degreeIn (pool A.sides) w) :
    ∃ B : Seed colour blue 4,Strong B ∧ A.order<B.order := by
  classical
  have lo:=D.lo
  let G := colourGraph colour sym blue
  let F := ((pool A.sides).filter (fun x=>decide (G.Adj w x))).toFinset
  have size : price m A.order+1≤F.card := by
    rw [show F.card=_ from List.toFinset_card_of_nodup (A.once.filter (fun x=>decide (G.Adj w x)))]
    rw [←List.countP_eq_length_filter]
    exact rich
  have hits (x) (hx : x∈F) : x∈pool A.sides ∧ colour w x=blue := by
    have e := List.mem_filter.mp (List.mem_toFinset.mp hx)
    exact ⟨e.1,(of_decide_eq_true e.2).2⟩
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<F.card)
  obtain ⟨i,hi⟩ : ∃ i,z∈A.sides i := by
    rcases List.mem_append.mp (hits z hz).1 with l|r
    · exact ⟨false,l⟩
    exact ⟨true,r⟩
  have no (x) (hx : x∈A.sides (!i)) : colour w x≠blue :=
    BipartiteLayerCleaning.no_opposite_touches (m:=m) (by omega) A.sides A.apart
      colour sym blue A.paths (by omega) (by omega) D.absent w (A.off w fresh)
      i z hi x hx (hits _ hz).2
  apply extend A D stock (!i) w (A.off w fresh) _ no
  rw [Bool.not_not]
  refine ⟨F,size,?_⟩
  intro x hx
  obtain ⟨atX,hit⟩:=hits x hx
  have cannot : x∉A.sides (!i) := fun mem=>no _ mem hit
  refine ⟨?_,hit⟩
  cases i
  · exact (List.mem_append.mp atX).resolve_right cannot
  exact (List.mem_append.mp atX).resolve_left cannot

theorem excludes (A : Seed colour blue 4) (D : Data colour sym blue)
    (stock : Strong A) (large : 4*m+1≤A.order) : False := by
  classical
  let P (n : Nat) := ∃ B : Seed colour blue 4,Strong B ∧ B.order=n
  let maxOrder:=Nat.findGreatest P (OddWideShore.Weak.ceiling m)
  obtain ⟨B,ready,size⟩ := Nat.findGreatest_spec (P:=P) (m:=A.order) (n:=OddWideShore.Weak.ceiling m)
    (A.upper D (by omega)) ⟨A,stock,rfl⟩
  change B.order=maxOrder at size
  have best (C : Seed colour blue 4) (valid : Strong C) : C.order≤maxOrder :=
    Nat.le_findGreatest (P:=P) (C.upper D (by omega)) ⟨C,valid,rfl⟩
  have low:=best A stock
  apply OddWideLayer.impossible B D (by omega)
  intro w hw
  by_contra! high
  obtain ⟨C,ok,more⟩:=extend_rich B D ready _ hw high
  have own:=best C ok
  omega

#print axioms excludes
end Erdos556External.OddWideSeed
