module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Even22PathNine10
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1100000
universe u

macro "even22PathFromList%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Erdos556External.PathExtension `Erdos556External.PathExtension.from_list))

private theorem saturated {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Path G.Adj 10) (absent : ¬Extends P) {x y : V}
    (different : x≠y) (freshX : ∀ k,P.vertex k≠x) (freshY : ∀ k,P.vertex k≠y)
    (first : G.Adj (P.vertex 0) x) (last : G.Adj y (P.vertex 3))
    (noEdge : ¬G.Adj x y) (noCrossX : ¬G.Adj x (P.vertex 2))
    (noCrossY : ¬G.Adj y (P.vertex 1))
    (dense : Fintype.card V+10≤degree G.Adj x+degree G.Adj (P.vertex 1)+
      degree G.Adj (P.vertex 2)+degree G.Adj y)
    : 2≤contacts P x ∧ 2≤contacts P y ∧
        ∀ z : Outside P,z.val≠x → z.val≠y →
          ∃ r : Fin 4,G.Adj (beacon P 0 (by decide) x y r) z.val := by
  classical
  have countX : contacts P x+contacts P (P.vertex 1)≤11 := by
    by_contra! more
    exact absent (insert_one (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P 0 (by decide) x freshX first (by change 12≤contacts P x+contacts P (P.vertex 1);omega))
  have countY : contacts P y+contacts P (P.vertex 2)≤11 := by
    by_contra! more
    exact absent (insert_one_right (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P 2 (by decide) y freshY last.symm (by change 12≤contacts P y+contacts P (P.vertex 2);omega))
  let A := Σ r : Fin 4,{w : Outside P // G.Adj (beacon P 0 (by decide) x y r) w.val}
  let X : Outside P := ⟨x,freshX⟩
  let Y : Outside P := ⟨y,freshY⟩
  have missesX (r : Fin 4) : ¬G.Adj (beacon P 0 (by decide) x y r) X.val := by
    fin_cases r
    · exact G.irrefl
    · intro e
      exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
        P x freshX 0 1 rfl first.symm e.symm)
    · exact fun e=>noCrossX e.symm
    exact fun e=>noEdge e.symm
  have missesY (r : Fin 4) : ¬G.Adj (beacon P 0 (by decide) x y r) Y.val := by
    fin_cases r
    · exact noEdge
    · exact fun e=>noCrossY e.symm
    · intro e
      exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
        P y freshY 2 3 rfl e.symm last)
    exact G.irrefl
  let send : A ⊕ Fin 2 → Outside P := Sum.elim (fun a=>a.2.val) (fun k=>if k=0 then X else Y)
  have once : Function.Injective send := by
    rintro (⟨r,a⟩|k) (⟨s,b⟩|l) same
    · have vertices : a.val=b.val := same
      have equal : r=s := by
        by_contra ne
        have differentIndices : r.val≠s.val := fun v=>ne (Fin.ext v)
        by_cases increasing : r.val<s.val
        · exact absent (from_common_neighbor (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
            P 0 (by decide) x y different freshX freshY first last r s increasing
            a.val.val a.val.property a.property (vertices ▸ b.property))
        exact absent (from_common_neighbor (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
          P 0 (by decide) x y different freshX freshY first last s r (by omega)
          b.val.val b.val.property b.property (vertices.symm ▸ a.property))
      subst s
      have eq : a=b := Subtype.ext vertices
      subst b
      rfl
    · fin_cases l
      · exact (missesX r ((show a.val=X from same) ▸ a.property)).elim
      exact (missesY r ((show a.val=Y from same) ▸ a.property)).elim
    · fin_cases k
      · exact (missesX s ((show b.val=X from same.symm) ▸ b.property)).elim
      exact (missesY s ((show b.val=Y from same.symm) ▸ b.property)).elim
    fin_cases k <;> fin_cases l
    · rfl
    · exact (different (congrArg Subtype.val (show X=Y from same))).elim
    · exact (different (congrArg Subtype.val (show X=Y from same.symm))).elim
    rfl
  have packed := Fintype.card_le_of_injective send once
  have stock := packed
  have members (r : Fin 4) :
      Fintype.card {w : Outside P // G.Adj (beacon P 0 (by decide) x y r) w.val} =
        outsideContacts P (beacon P 0 (by decide) x y r) := rfl
  have four : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simp only [Fintype.card_sum,Fintype.card_fin,A,Fintype.card_sigma,members] at stock
  simp [four,beacon] at stock
  have dx:=degree_split P x
  have d1:=degree_split P (P.vertex 1)
  have d2:=degree_split P (P.vertex 2)
  have dy:=degree_split P y
  have physical := card_outside P
  have exactStock : Fintype.card (A ⊕ Fin 2)=Fintype.card (Outside P) := by
    have lower : Fintype.card (Outside P) ≤ Fintype.card (A ⊕ Fin 2) := by
      simp only [Fintype.card_sum,Fintype.card_fin,A,Fintype.card_sigma,members]
      simp [four,beacon]
      omega
    exact Nat.le_antisymm packed lower
  have cap1 := contacts_at_vertex_bound (fun _ h=>G.irrefl h) P (1:Fin 10)
  have cap2 := contacts_at_vertex_bound (fun _ h=>G.irrefl h) P (2:Fin 10)
  refine ⟨by omega,by omega,?_⟩
  intro z nx ny
  have onto : Function.Surjective send :=
    (Fintype.bijective_iff_injective_and_card send).mpr ⟨once,exactStock⟩ |>.2
  obtain ⟨image,same⟩ := onto z
  rcases image with ⟨r,w⟩|k
  · have eq : w.val=z := same
    exact ⟨r,eq ▸ w.property⟩
  fin_cases k
  · exact (nx (congrArg Subtype.val (show X=z from same)).symm).elim
  exact (ny (congrArg Subtype.val (show Y=z from same)).symm).elim

private theorem fan_cap {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Path G.Adj 10) (absent : ¬Extends P) {δ : Nat} (minimum : ∀ v,δ≤degree G.Adj v)
    (stock : 35≤δ) (dense : Fintype.card V+10≤4*δ)
    (i j : Fin 10) (gap : j.val=i.val+2) :
    Fintype.card {x : Outside P // G.Adj (P.vertex i) x.val ∧ G.Adj (P.vertex j) x.val}≤4 := by
  classical
  let Fan := {x : Outside P // G.Adj (P.vertex i) x.val ∧ G.Adj (P.vertex j) x.val}
  let map (a : Σ x : Fan,{z : Outside P // G.Adj x.val.val z.val}) : Outside P := a.2.val
  have once : Function.Injective map := by
    rintro ⟨x,z⟩ ⟨y,w⟩ eq
    have zw : z.val=w.val := eq
    have xy : x=y := by
      by_contra ne
      have dz : x.val.val≠z.val.val := fun eq=>G.irrefl (show G.Adj z.val.val z.val.val by simpa only [eq] using z.property)
      have dw : y.val.val≠z.val.val := by
        intro eq
        have same : y.val.val=w.val.val := eq.trans (congrArg Subtype.val zw)
        exact G.irrefl (show G.Adj w.val.val w.val.val by simpa only [same] using w.property)
      have dy : x.val.val≠y.val.val := fun eq=>ne (Subtype.ext (Subtype.ext eq))
      have sep : P.vertex i≠P.vertex j := fun eq=>by
        have values := congrArg Fin.val (P.injective eq)
        omega
      apply absent
      refine (even22PathFromList%) P i j [P.vertex i,x.val.val,z.val.val,y.val.val,P.vertex j]
        (by omega) (by change j.val < i.val+4;omega) (by change i.val+4 ≤ j.val+2;omega)
        ?_ rfl rfl rfl ?_
      · refine ⟨?_,.cons x.property.1 (.cons z.property (.cons ?_ (.cons y.property.2.symm (.single _))))⟩
        · simp [List.nodup_cons,sep,dz,dw.symm,dy,x.val.property,y.val.property,z.val.property,
            fun k=>(x.val.property k).symm,fun k=>(y.val.property k).symm,fun k=>(z.val.property k).symm]
        rw [zw]
        exact w.property.symm
      intro v mem firstNe lastNe k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl
      · exact (firstNe rfl).elim
      · exact x.val.property k
      · exact z.val.property k
      · exact y.val.property k
      exact (lastNe rfl).elim
    subst y
    exact congrArg (Sigma.mk x) (Subtype.ext zw)
  have count := Fintype.card_le_of_injective map once
  rw [Fintype.card_sigma] at count
  have per (x : Fan) : δ-10≤Fintype.card {z : Outside P // G.Adj x.val.val z.val} := by
    have total := degree_split P x.val.val
    have inside := contacts_bound P x.val.val
    have lower := minimum x.val.val
    change δ-10≤outsideContacts P x.val.val
    omega
  have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset Fan)) (fun x _=>per x)
  simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at sum
  change Fintype.card Fan≤4
  by_contra! large
  have low : 5*(δ-10)≤Fintype.card Fan*(δ-10) := Nat.mul_le_mul_right _ (by omega)
  have order := card_outside P
  omega

private theorem chain_of_tail {V : Type u} (G : SimpleGraph V) (entries : List V) (x : V)
    (pair : (entries++[x]).Pairwise G.Adj) : Erdos556Splices.Chain G.Adj (entries++[x]) := by
  induction entries with
  | nil => exact .single _
  | cons a rest ih =>
    obtain ⟨first, remaining⟩ := List.pairwise_cons.mp pair
    have tail := ih remaining
    cases rest with
    | nil => exact .cons (first x (by simp)) tail
    | cons b rest => exact .cons (first b (by simp)) tail

private theorem clique_no_extra {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Path G.Adj 10) (absent : ¬Extends P) (a j : Fin 10) (different : a≠j)
    (S : Finset (Outside P)) (size : 9≤S.card)
    (anchor : ∀ w∈S,G.Adj (P.vertex a) w.val)
    (clique : ∀ x∈S,∀ y∈S,x≠y→G.Adj x.val y.val)
    (x : Outside P) (xS : x∈S) (second : G.Adj x.val (P.vertex j)) : False := by
  classical
  let d := (j.val-a.val)+(a.val-j.val)
  have positive : 0<d := by
    have ne : a.val≠j.val := fun eq=>different (Fin.ext eq)
    unfold d
    omega
  have top : d≤9 := by dsimp [d]; omega
  have room : d-1≤(S.erase x).card := by rw [Finset.card_erase_of_mem xS]; omega
  obtain ⟨F,sub,count⟩ := Finset.exists_subset_card_eq room
  let frontList := F.toList.map (fun w : Outside P=>w.val)
  let walk := frontList++[x.val]
  have sizePrefix : frontList.length=d-1 := by simp [frontList,count]
  have sizeWalk : walk.length=(d-1)+1 := by simp [walk,sizePrefix]
  have belongs (v : V) (member : v∈walk) : ∃ y∈S,y.val=v := by
    rcases List.mem_append.mp member with inPrefix | inLast
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp inPrefix
      exact ⟨y,(Finset.mem_erase.mp (sub (Finset.mem_toList.mp hy))).2,rfl⟩
    exact ⟨x,xS,(List.mem_singleton.mp inLast).symm⟩
  have single : frontList.Nodup := F.nodup_toList.map Subtype.val_injective
  have fresh : x.val∉frontList := by
    intro member
    obtain ⟨y,hy,equal⟩ := List.mem_map.mp member
    exact (Finset.mem_erase.mp (sub (Finset.mem_toList.mp hy))).1 (Subtype.ext equal)
  have once : walk.Nodup := by
    simp [walk,List.nodup_append,single]
    exact fun v hv equal=>fresh (equal ▸ hv)
  have pair : walk.Pairwise G.Adj := by
    apply (List.nodup_iff_pairwise_ne.mp once).imp_of_mem
    intro u v memU memV ne
    obtain ⟨x,xS,equalX⟩ := belongs u memU
    obtain ⟨y,yS,equalY⟩ := belongs v memV
    rw [←equalX,←equalY]
    exact clique x xS y yS (fun equal=>ne (equalX.symm.trans ((congrArg Subtype.val equal).trans equalY)))
  let Q : Path G.Adj ((d-1)+1) :=
    Erdos556.IndexedPaths.ofList walk ⟨once,chain_of_tail G frontList x.val pair⟩ sizeWalk
  have closeAnchor (k : Fin ((d-1)+1)) : G.Adj (P.vertex a) (Q.vertex k) := by
    obtain ⟨w,member,eq⟩ := belongs (Q.vertex k) (List.getElem_mem _)
    rw [←eq]
    exact anchor w member
  have freshQ (i : Fin 10) (k : Fin ((d-1)+1)) : P.vertex i≠Q.vertex k := by
    obtain ⟨w,member,eq⟩ := belongs (Q.vertex k) (List.getElem_mem _)
    rw [←eq]
    exact w.property i
  have finish : Q.vertex (Fin.last (d-1))=x.val := by
    change walk[d-1]'(by omega)=x.val
    have long : d-1<(frontList++[x.val]).length := by simpa only [walk] using (show d-1<walk.length by omega)
    change (frontList++[x.val])[d-1]'long=x.val
    rw [List.getElem_append_right (by omega)]
    have index : d-1-frontList.length=0 := by omega
    simp [index]
  by_cases increasing : a.val<j.val
  · apply absent
    refine bridge_detour P Q freshQ a j increasing ?_ ?_ (closeAnchor 0) ?_
    · dsimp [d]
      omega
    · dsimp [d]
      omega
    change G.Adj (Q.vertex (Fin.last (d-1))) (P.vertex j)
    rw [finish]
    exact second
  have decreasing : j.val<a.val := by
    have ne : a.val≠j.val := fun eq=>different (Fin.ext eq)
    omega
  let R := PathExtension.reversed (fun _ _ (e : G.Adj _ _)=>e.symm) Q
  have reverseStart : R.vertex 0=x.val := by
    change Q.vertex ⟨d-1-0,_⟩=x.val
    have label : (⟨d-1-0,by omega⟩ : Fin ((d-1)+1))=Fin.last (d-1) :=
      Fin.ext (Nat.sub_zero _)
    rwa [label]
  have reverseEnd : R.vertex (Fin.last (d-1))=Q.vertex 0 := by
    change Q.vertex ⟨d-1-(d-1),_⟩=Q.vertex 0
    congr 1
    simp
  apply absent
  refine bridge_detour P R (fun i k=>freshQ i _) j a decreasing ?_ ?_ ?_ ?_
  · dsimp [d]
    omega
  · dsimp [d]
    omega
  · change G.Adj (P.vertex j) (R.vertex 0)
    rw [reverseStart]
    exact second.symm
  change G.Adj (R.vertex (Fin.last (d-1))) (P.vertex a)
  rw [reverseEnd]
  exact (closeAnchor 0).symm

private theorem second_contact {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Path G.Adj 10) (a : Fin 10) (x : Outside P) (many : 2≤contacts P x.val) :
    ∃ j : Fin 10,j≠a ∧ G.Adj x.val (P.vertex j) := by
  classical
  by_contra! no
  let row := (Finset.univ : Finset (Fin 10)).filter (fun j=>G.Adj x.val (P.vertex j))
  have sub : row⊆{a} := by
    intro j mem
    apply Finset.mem_singleton.mpr
    by_contra ne
    exact no j ne (Finset.mem_filter.mp mem).2
  have size := Finset.card_le_card sub
  rw [Finset.card_singleton] at size
  have count : contacts P x.val=row.card := Fintype.card_subtype _
  omega

private theorem anchor_many {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Path G.Adj 10) (absent : ¬Extends P) {δ : Nat} (minimum : ∀ v,δ≤degree G.Adj v)
    (stock : 35≤δ) (dense : Fintype.card V+10≤4*δ)
    (i j : Fin 10) (gap : j.val=i.val+2) (left : Bool) :
    let a := if left then i else j
    let b := if left then j else i
    let S := (Finset.univ : Finset (Outside P)).filter
      (fun x=>G.Adj (P.vertex a) x.val ∧ ¬G.Adj x.val (P.vertex b))
    21≤S.card := by
  classical
  dsimp only
  let a := if left then i else j
  let b := if left then j else i
  let S := (Finset.univ : Finset (Outside P)).filter
      (fun x=>G.Adj (P.vertex a) x.val ∧ ¬G.Adj x.val (P.vertex b))
  let Fan := {x : Outside P // G.Adj (P.vertex i) x.val ∧ G.Adj (P.vertex j) x.val}
  let A := {x : Outside P // G.Adj (P.vertex a) x.val}
  have cap : Fintype.card Fan≤4 := fan_cap G P absent minimum stock dense i j gap
  have hits (x : A) (other : G.Adj x.val.val (P.vertex b)) :
      G.Adj (P.vertex i) x.val.val ∧ G.Adj (P.vertex j) x.val.val := by
    cases left
    · exact ⟨other.symm,x.property⟩
    exact ⟨x.property,other.symm⟩
  let send (x : A) : Fan ⊕ ↥S :=
    if other : G.Adj x.val.val (P.vertex b) then .inl ⟨x.val,hits x other⟩
    else .inr ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property,other⟩⟩
  have inj : Function.Injective send := by
    intro x y eq
    by_cases hx : G.Adj x.val.val (P.vertex b) <;> by_cases hy : G.Adj y.val.val (P.vertex b)
    · simp only [send,dite_eq_left hx,dite_eq_left hy,Sum.inl.injEq] at eq
      exact Subtype.ext (congrArg (fun x : Fan=>x.val) eq)
    · simp [send,hx,hy] at eq
    · simp [send,hx,hy] at eq
    simp only [send,dite_eq_right hx,dite_eq_right hy,Sum.inr.injEq] at eq
    exact Subtype.ext (congrArg (fun x : ↥S=>x.val) eq)
  have bound := Fintype.card_le_of_injective send inj
  rw [Fintype.card_sum,Fintype.card_coe] at bound
  have enough := minimum (P.vertex a)
  have split := degree_split P (P.vertex a)
  have cp := contacts_bound P (P.vertex a)
  change outsideContacts P (P.vertex a)≤Fintype.card Fan+S.card at bound
  change 21≤S.card
  omega


theorem extend_stock35 {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 35≤δ) (dense : Fintype.card V+10≤4*δ)
    (P : Path G.Adj 10) : Extends P := by
  classical
  by_contra absent
  let X := (Finset.univ : Finset (Outside P)).filter
    (fun x=>G.Adj (P.vertex 0) x.val ∧ ¬G.Adj x.val (P.vertex 2))
  let Y := (Finset.univ : Finset (Outside P)).filter
    (fun y=>G.Adj (P.vertex 3) y.val ∧ ¬G.Adj y.val (P.vertex 1))
  have sizeX : 21≤X.card := anchor_many G P absent minimum stock dense 0 2 rfl true
  have sizeY : 21≤Y.card := anchor_many G P absent minimum stock dense 1 3 rfl false
  have memberX {x : Outside P} (mem : x∈X) :
      G.Adj (P.vertex 0) x.val ∧ ¬G.Adj x.val (P.vertex 2) := (Finset.mem_filter.mp mem).2
  have memberY {y : Outside P} (mem : y∈Y) :
      G.Adj (P.vertex 3) y.val ∧ ¬G.Adj y.val (P.vertex 1) := (Finset.mem_filter.mp mem).2
  have pair {x y : Outside P} (xX : x∈X) (yY : y∈Y) (different : x≠y) (noEdge : ¬G.Adj x.val y.val) :
      2≤contacts P x.val ∧ 2≤contacts P y.val ∧
        ∀ z : Outside P,z≠x → z≠y → ∃ r : Fin 4,G.Adj (beacon P 0 (by decide) x.val y.val r) z.val := by
    have inputs : Fintype.card V+10≤degree G.Adj x.val+degree G.Adj (P.vertex 1)+
        degree G.Adj (P.vertex 2)+degree G.Adj y.val := by
      have a:=minimum x.val
      have b:=minimum (P.vertex 1)
      have c:=minimum (P.vertex 2)
      have d:=minimum y.val
      omega
    obtain ⟨manyX,manyY,cover⟩ := saturated G P absent
      (fun eq=>different (Subtype.ext eq)) x.property y.property (memberX xX).1
      (memberY yY).1.symm noEdge (memberX xX).2 (memberY yY).2 inputs
    exact ⟨manyX,manyY,fun z nx ny=>cover z (fun eq=>nx (Subtype.ext eq)) (fun eq=>ny (Subtype.ext eq))⟩
  have smallX (y : Outside P) (yY : y∈Y) :
      (X.filter (fun x=>x≠y ∧ ¬G.Adj x.val y.val)).card≤8 := by
    let B := X.filter (fun x=>x≠y ∧ ¬G.Adj x.val y.val)
    change B.card≤8
    by_contra! large
    have joined (x : Outside P) (hx : x∈B) (z : Outside P) (hz : z∈B) (different : x≠z) :
        G.Adj x.val z.val := by
      obtain ⟨xX,xy,edge⟩ := Finset.mem_filter.mp hx
      obtain ⟨zX,zy,zedge⟩ := Finset.mem_filter.mp hz
      obtain ⟨r,hr⟩ := (pair xX yY xy edge).2.2 z different.symm zy
      have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
      rcases options with rfl|rfl|rfl|rfl
      · exact hr
      · exact (absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
          P z.val z.property 0 1 rfl (memberX zX).1.symm hr.symm)).elim
      · exact ((memberX zX).2 hr.symm).elim
      exact (zedge hr.symm).elim
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<B.card by omega)
    obtain ⟨xX,xy,noEdge⟩ := Finset.mem_filter.mp hx
    obtain ⟨j,ne,hit⟩ := second_contact G P 0 x (pair xX yY xy noEdge).1
    exact clique_no_extra G P absent 0 j ne.symm B (by omega)
      (fun z hz=>(memberX (Finset.mem_filter.mp hz).1).1) joined x hx hit
  have smallY (x : Outside P) (xX : x∈X) :
      (Y.filter (fun y=>y≠x ∧ ¬G.Adj y.val x.val)).card≤8 := by
    let B := Y.filter (fun y=>y≠x ∧ ¬G.Adj y.val x.val)
    change B.card≤8
    by_contra! large
    have joined (y : Outside P) (hy : y∈B) (z : Outside P) (hz : z∈B) (different : y≠z) :
        G.Adj y.val z.val := by
      obtain ⟨yY,yx,edge⟩ := Finset.mem_filter.mp hy
      obtain ⟨zY,zx,zedge⟩ := Finset.mem_filter.mp hz
      obtain ⟨r,hr⟩ := (pair xX yY yx.symm (fun e=>edge e.symm)).2.2 z zx different.symm
      have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
      rcases options with rfl|rfl|rfl|rfl
      · exact (zedge hr.symm).elim
      · exact ((memberY zY).2 hr.symm).elim
      · exact (absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
          P z.val z.property 2 3 rfl hr.symm (memberY zY).1.symm)).elim
      exact hr
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<B.card by omega)
    obtain ⟨yY,yx,noEdge⟩ := Finset.mem_filter.mp hy
    obtain ⟨j,ne,hit⟩ := second_contact G P 3 y (pair xX yY yx.symm (fun e=>noEdge e.symm)).2.1
    exact clique_no_extra G P absent 3 j ne.symm B (by omega)
      (fun z hz=>(memberY (Finset.mem_filter.mp hz).1).1) joined y hy hit
  have manyNeighbors (S : Finset (Outside P)) (w : Outside P) (large : 21≤S.card)
      (bad : (S.filter (fun z=>z≠w ∧ ¬G.Adj z.val w.val)).card≤8) :
      12≤(S.filter (fun z=>G.Adj z.val w.val)).card := by
    let positive := S.filter (fun z=>G.Adj z.val w.val)
    let negative := S.filter (fun z=>¬G.Adj z.val w.val)
    have split : positive.card+negative.card=S.card := by
      rw [←Finset.card_union_of_disjoint]
      · congr 1
        ext z
        by_cases hit : G.Adj z.val w.val <;> simp [positive,negative,hit]
      · exact Finset.disjoint_left.mpr (fun z pos neg=>
          (Finset.mem_filter.mp neg).2 (Finset.mem_filter.mp pos).2)
    have sub : negative⊆insert w (S.filter (fun z=>z≠w ∧ ¬G.Adj z.val w.val)) := by
      intro z mem
      by_cases same : z=w
      · exact Finset.mem_insert.mpr (.inl same)
      have found := Finset.mem_filter.mp mem
      exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨found.1,same,found.2⟩))
    have cap := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    change 12≤positive.card
    omega
  have erase (S : Finset (Outside P)) (w : Outside P) : S.card≤(S.erase w).card+1 := by
    by_cases mem : w∈S
    · rw [Finset.card_erase_of_mem mem]
      omega
    simp [Finset.erase_eq_of_notMem mem]
  obtain ⟨y₁,y₁Y⟩ := Finset.card_pos.mp (show 0<Y.card by omega)
  let nx := X.filter (fun x=>G.Adj x.val y₁.val)
  have plentyX : 12≤nx.card := manyNeighbors X y₁ sizeX (smallX y₁ y₁Y)
  obtain ⟨x₁,h₁⟩ := Finset.card_pos.mp (show 0<nx.card by omega)
  have firstErase := erase nx x₁
  obtain ⟨x₂,h₂⟩ := Finset.card_pos.mp (show 0<(nx.erase x₁).card by omega)
  obtain ⟨x₂x₁,h₂⟩ := Finset.mem_erase.mp h₂
  obtain ⟨x₁X,x₁y₁⟩ := Finset.mem_filter.mp h₁
  obtain ⟨x₂X,x₂y₁⟩ := Finset.mem_filter.mp h₂
  let ny := Y.filter (fun y=>G.Adj y.val x₂.val)
  have plentyY : 12≤ny.card := manyNeighbors Y x₂ sizeY (smallY x₂ x₂X)
  have secondErase := erase ny y₁
  have thirdErase := erase (ny.erase y₁) x₁
  obtain ⟨y₂,h₃⟩ := Finset.card_pos.mp (show 0<((ny.erase y₁).erase x₁).card by omega)
  obtain ⟨y₂x₁,h₃⟩ := Finset.mem_erase.mp h₃
  obtain ⟨y₂y₁,h₃⟩ := Finset.mem_erase.mp h₃
  obtain ⟨y₂Y,y₂x₂⟩ := Finset.mem_filter.mp h₃
  have nyx : y₁.val≠x₁.val := G.ne_of_adj x₁y₁.symm
  have nx₂x : x₂.val≠x₁.val := fun eq=>x₂x₁ (Subtype.ext eq)
  have nx₂y : x₂.val≠y₁.val := G.ne_of_adj x₂y₁
  have ny₂x : y₂.val≠x₁.val := fun eq=>y₂x₁ (Subtype.ext eq)
  have ny₂y : y₂.val≠y₁.val := fun eq=>y₂y₁ (Subtype.ext eq)
  have ny₂x₂ : y₂.val≠x₂.val := G.ne_of_adj y₂x₂
  apply absent
  refine (even22PathFromList%) P 0 3 [P.vertex 0,x₁.val,y₁.val,x₂.val,y₂.val,P.vertex 3]
    (by decide) (by change 3<0+5;decide) (by change 0+5≤3+2;decide) ?_ rfl rfl rfl ?_
  · refine ⟨?_,.cons (memberX x₁X).1 (.cons x₁y₁
        (.cons x₂y₁.symm (.cons y₂x₂.symm (.cons (memberY y₂Y).1.symm (.single _)))))⟩
    have endpoints : P.vertex 0≠P.vertex 3 :=
      fun eq=>(by decide : (0 : Fin 10)≠3) (P.injective eq)
    simp [List.nodup_cons,x₁.property,x₂.property,y₁.property,y₂.property,
      fun k=>(x₁.property k).symm,fun k=>(x₂.property k).symm,
      fun k=>(y₁.property k).symm,fun k=>(y₂.property k).symm,
      nyx.symm,nx₂x.symm,nx₂y.symm,ny₂x.symm,ny₂y.symm,ny₂x₂.symm,endpoints]
  · intro v member notStart notFinish k
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (notStart rfl)
    · exact x₁.property k
    · exact y₁.property k
    · exact x₂.property k
    · exact y₂.property k
    exact False.elim (notFinish rfl)

theorem extend {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 37≤δ) (dense : Fintype.card V+10≤4*δ)
    (P : Path G.Adj 10) : Extends P :=
  extend_stock35 G minimum (by omega) dense P

#print axioms extend_stock35
#print axioms extend
end Erdos556External.Even22PathNine10
