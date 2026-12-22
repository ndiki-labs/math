module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Odd29PathNine9Stock45
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1100000
universe u

macro "odd29Path9FromList%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Erdos556External.PathExtension `Erdos556External.PathExtension.from_list))

private theorem saturated {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Path G.Adj 10) (absent : ¬Extends P) {x y : V}
    (different : x≠y) (freshX : ∀ k,P.vertex k≠x) (freshY : ∀ k,P.vertex k≠y)
    (first : G.Adj (P.vertex 0) x) (last : G.Adj y (P.vertex 3))
    (noEdge : ¬G.Adj x y) (noCrossX : ¬G.Adj x (P.vertex 2))
    (noCrossY : ¬G.Adj y (P.vertex 1))
    (dense : Fintype.card V+9≤degree G.Adj x+degree G.Adj (P.vertex 1)+
      degree G.Adj (P.vertex 2)+degree G.Adj y)
    : (2≤contacts P x ∨ 2≤contacts P y) ∧
        ∀ z w : Outside P,z.val≠x → z.val≠y → w.val≠x → w.val≠y →
          (∀ r : Fin 4,¬G.Adj (beacon P 0 (by decide) x y r) z.val) →
          (∀ r : Fin 4,¬G.Adj (beacon P 0 (by decide) x y r) w.val) → z=w := by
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
  have lower : Fintype.card (Outside P)≤Fintype.card (A ⊕ Fin 2)+1 := by
    simp only [Fintype.card_sum,Fintype.card_fin,A,Fintype.card_sigma,members]
    simp [four,beacon]
    omega
  have cap1 := contacts_at_vertex_bound (fun _ h=>G.irrefl h) P (1:Fin 10)
  have cap2 := contacts_at_vertex_bound (fun _ h=>G.irrefl h) P (2:Fin 10)
  refine ⟨by omega,?_⟩
  intro z w zx zy wx wy missingZ missingW
  let used := (Finset.univ : Finset (A ⊕ Fin 2)).image send
  have usedCount : used.card=Fintype.card (A ⊕ Fin 2) := by
    rw [Finset.card_image_of_injective _ once,Finset.card_univ]
  let rest := (Finset.univ : Finset (Outside P)) \ used
  have restCount : rest.card≤1 := by
    dsimp only [rest]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,usedCount]
    omega
  have unseen (t : Outside P) (nx : t.val≠x) (ny : t.val≠y)
      (missing : ∀ r : Fin 4,¬G.Adj (beacon P 0 (by decide) x y r) t.val) : t∈rest := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro mem
    obtain ⟨image,_,same⟩ := Finset.mem_image.mp mem
    rcases image with ⟨r,v⟩|k
    · exact missing r ((show v.val=t from same) ▸ v.property)
    fin_cases k
    · exact nx (congrArg Subtype.val (show X=t from same)).symm
    exact ny (congrArg Subtype.val (show Y=t from same)).symm
  exact Finset.card_le_one.mp restCount z (unseen z zx zy missingZ) w (unseen w wx wy missingW)

private theorem fan_cap {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Path G.Adj 10) (absent : ¬Extends P) {δ : Nat} (minimum : ∀ v,δ≤degree G.Adj v)
    (stock : 45≤δ) (dense : Fintype.card V+9≤4*δ)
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
      refine (odd29Path9FromList%) P i j [P.vertex i,x.val.val,z.val.val,y.val.val,P.vertex j]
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
    (stock : 45≤δ) (dense : Fintype.card V+9≤4*δ)
    (i j : Fin 10) (gap : j.val=i.val+2) (left : Bool) :
    let a := if left then i else j
    let b := if left then j else i
    let S := (Finset.univ : Finset (Outside P)).filter
      (fun x=>G.Adj (P.vertex a) x.val ∧ ¬G.Adj x.val (P.vertex b))
    31≤S.card := by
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
  change 31≤S.card
  omega


private theorem filter_neighbours {Z : Type u} [DecidableEq Z] (R : Z → Z → Prop)
    [DecidableRel R] (S : Finset Z) (w : Z) (cap : Nat)
    (bad : (S.filter (fun z => z≠w ∧ ¬R w z)).card≤cap) :
    S.card≤(S.filter (R w)).card+cap+1 := by
  let N := S.filter (R w)
  let B := S.filter (fun z => z≠w ∧ ¬R w z)
  have sub : S⊆insert w (N∪B) := by
    intro z zs
    by_cases eq : z=w
    · exact Finset.mem_insert.mpr (.inl eq)
    apply Finset.mem_insert.mpr
    right
    by_cases adjacent : R w z
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨zs,adjacent⟩))
    exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨zs,eq,adjacent⟩))
  have sum := (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_union_le N B)))
  change B.card≤cap at bad
  change S.card≤N.card+cap+1
  omega

private theorem choose_clique {Z : Type u} [DecidableEq Z] (R : Z → Z → Prop)
    [DecidableRel R] (symm : ∀ ⦃a b⦄,R a b→R b a) (loop : ∀ a,¬R a a) (k : Nat)
    (S : Finset Z) (size : 2*k-1≤S.card)
    (cap : ∀ w∈S,(S.filter (fun z=>z≠w ∧ ¬R w z)).card≤1) :
    ∃ C⊆S,k≤C.card ∧ ∀ a∈C,∀ b∈C,a≠b→R a b := by
  induction k generalizing S with
  | zero => exact ⟨∅,Finset.empty_subset _,by simp⟩
  | succ k ih =>
    obtain ⟨w,ws⟩ := Finset.card_pos.mp (by omega : 0<S.card)
    let N := S.filter (R w)
    have count : S.card≤N.card+1+1 := filter_neighbours R S w 1 (cap w ws)
    have contained : N⊆S := Finset.filter_subset _ _
    have capN (a : Z) (mem : a∈N) : (N.filter (fun z=>z≠a ∧ ¬R a z)).card≤1 := by
      have subset : N.filter (fun z=>z≠a ∧ ¬R a z)⊆S.filter (fun z=>z≠a ∧ ¬R a z) :=
        Finset.filter_subset_filter _ contained
      exact (Finset.card_le_card subset).trans (cap a (contained mem))
    obtain ⟨C,sub,number,edges⟩ := ih N (by omega) capN
    have fresh : w∉C := fun mem=>loop w (Finset.mem_filter.mp (sub mem)).2
    refine ⟨insert w C,Finset.insert_subset_iff.mpr ⟨ws,sub.trans contained⟩,?_,?_⟩
    · rw [Finset.card_insert_of_notMem fresh]
      omega
    intro a aC b bC different
    obtain equalA | inA := Finset.mem_insert.mp aC
    · obtain equalB | inB := Finset.mem_insert.mp bC
      · exact (different (equalA.trans equalB.symm)).elim
      rw [equalA]
      exact (Finset.mem_filter.mp (sub inB)).2
    obtain equalB | inB := Finset.mem_insert.mp bC
    · rw [equalB]
      exact symm (Finset.mem_filter.mp (sub inA)).2
    exact edges a inA b inB different

private theorem bridge_from_three {Z : Type u} [DecidableEq Z] (R : Z → Z → Prop)
    [DecidableRel R] (symm : ∀ ⦃a b⦄,R a b→R b a) (T S : Finset Z) (size : 31≤S.card)
    (chosen : 3≤T.card)
    (many : ∀ w∈T,S.card≤(S.filter (R w)).card+19) :
    ∃ x∈T,∃ y∈S,∃ z∈T,∃ w∈S,x≠z ∧ y≠w ∧ x≠w ∧ R x y ∧ R y z ∧ R z w := by
  have common : ∃ x∈T,∃ z∈T,x≠z ∧ ∃ y∈S,R x y ∧ R z y := by
    by_contra! absent
    obtain ⟨a,aT⟩ := Finset.card_pos.mp (by omega : 0<T.card)
    have afterA : (T.erase a).card=T.card-1 := Finset.card_erase_of_mem aT
    obtain ⟨b,bT'⟩ := Finset.card_pos.mp (by omega : 0<(T.erase a).card)
    obtain ⟨ba,bT⟩ := Finset.mem_erase.mp bT'
    have afterB : ((T.erase a).erase b).card=(T.erase a).card-1 := Finset.card_erase_of_mem bT'
    obtain ⟨c,cT''⟩ := Finset.card_pos.mp (by omega : 0<((T.erase a).erase b).card)
    obtain ⟨cb,cT'⟩ := Finset.mem_erase.mp cT''
    obtain ⟨ca,cT⟩ := Finset.mem_erase.mp cT'
    let N (w : Z) := S.filter (R w)
    have apart (u v : Z) (uT : u∈T) (vT : v∈T) (different : u≠v) : Disjoint (N u) (N v) :=
      Finset.disjoint_left.mpr (fun y hy hz =>
        absent u uT v vT different y (Finset.mem_filter.mp hy).1
          (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2)
    have ab := apart a b aT bT ba.symm
    have ac := apart a c aT cT ca.symm
    have bc := apart b c bT cT cb.symm
    have count := Finset.card_le_card (show (N a∪N b)∪N c⊆S from
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _))
    have disjoint : Disjoint (N a∪N b) (N c) := Finset.disjoint_union_left.mpr ⟨ac,bc⟩
    rw [Finset.card_union_of_disjoint disjoint,Finset.card_union_of_disjoint ab] at count
    have na : S.card≤(N a).card+19 := many a aT
    have nb : S.card≤(N b).card+19 := many b bT
    have nc : S.card≤(N c).card+19 := many c cT
    omega
  obtain ⟨x,xT,z,zT,xz,y,yS,xy,zy⟩ := common
  let N := S.filter (R z)
  have count : 12≤N.card := by
    have enough : S.card≤N.card+19 := many z zT
    omega
  have room : ∃ w∈N,w≠x ∧ w≠y := by
    by_contra! absent
    have subset : N⊆{x,y} := by
      intro w mem
      by_cases eq : w=x
      · exact Finset.mem_insert.mpr (.inl eq)
      exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (absent w mem eq)))
    have size := (Finset.card_le_card subset).trans (Finset.card_insert_le x ({y} : Finset Z))
    rw [Finset.card_singleton] at size
    omega
  obtain ⟨w,hw,wx,wy⟩ := room
  exact ⟨x,xT,y,yS,z,zT,w,(Finset.mem_filter.mp hw).1,xz,wy.symm,wx.symm,xy,symm zy,(Finset.mem_filter.mp hw).2⟩

private theorem count_good {Z : Type u} [DecidableEq Z] (R : Z → Z → Prop)
    [DecidableRel R] (M : Z → Prop) [DecidablePred M] (S : Finset Z) (w : Z)
    (multi : (S.filter (fun z=>z≠w ∧ ¬R w z ∧ M z)).card≤16)
    (single : (S.filter (fun z=>z≠w ∧ ¬R w z ∧ ¬M z)).card≤2) :
    S.card≤(S.filter (R w)).card+19 := by
  let B := S.filter (fun z=>z≠w ∧ ¬R w z)
  let M1 := S.filter (fun z=>z≠w ∧ ¬R w z ∧ M z)
  let M0 := S.filter (fun z=>z≠w ∧ ¬R w z ∧ ¬M z)
  have sub : B⊆M1∪M0 := by
    intro z mem
    obtain ⟨hz,ne,notAdjacent⟩ := Finset.mem_filter.mp mem
    by_cases m : M z
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hz,ne,notAdjacent,m⟩))
    exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hz,ne,notAdjacent,m⟩))
  have count := (Finset.card_le_card sub).trans (Finset.card_union_le M1 M0)
  change M1.card≤16 at multi
  change M0.card≤2 at single
  have bad : B.card≤18 := by omega
  simpa using filter_neighbours R S w 18 bad

theorem extend {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 45≤δ) (dense : Fintype.card V+9≤4*δ)
    (P : Path G.Adj 10) : Extends P := by
  classical
  by_contra absent
  let X := (Finset.univ : Finset (Outside P)).filter
    (fun x=>G.Adj (P.vertex 0) x.val ∧ ¬G.Adj x.val (P.vertex 2))
  let Y := (Finset.univ : Finset (Outside P)).filter
    (fun y=>G.Adj (P.vertex 3) y.val ∧ ¬G.Adj y.val (P.vertex 1))
  have sizeX : 31≤X.card := anchor_many G P absent minimum stock dense 0 2 rfl true
  have sizeY : 31≤Y.card := anchor_many G P absent minimum stock dense 1 3 rfl false
  have memberX {x : Outside P} (mem : x∈X) :
      G.Adj (P.vertex 0) x.val ∧ ¬G.Adj x.val (P.vertex 2) := (Finset.mem_filter.mp mem).2
  have memberY {y : Outside P} (mem : y∈Y) :
      G.Adj (P.vertex 3) y.val ∧ ¬G.Adj y.val (P.vertex 1) := (Finset.mem_filter.mp mem).2
  let R (x y : Outside P) := G.Adj x.val y.val
  let M (x : Outside P) := 2≤contacts P x.val
  let B (S : Finset (Outside P)) (w : Outside P) :=
    S.filter (fun z=>z≠w ∧ ¬R w z ∧ M z)
  have symm : ∀ ⦃a b⦄,R a b→R b a := fun _ _ edge=>edge.symm
  have loop : ∀ a,¬R a a := fun _ edge=>G.irrefl edge
  have distinctIn (x y : Outside P) (different : x≠y) : x.val≠y.val :=
    fun eq=>different (Subtype.ext eq)
  have pair {x y : Outside P} (xX : x∈X) (yY : y∈Y) (different : x≠y) (noEdge : ¬R x y) :
      (M x ∨ M y) ∧ ∀ z w : Outside P,z≠x → z≠y → w≠x → w≠y →
        (∀ r : Fin 4,¬G.Adj (beacon P 0 (by decide) x.val y.val r) z.val) →
        (∀ r : Fin 4,¬G.Adj (beacon P 0 (by decide) x.val y.val r) w.val) → z=w := by
    have inputs : Fintype.card V+9≤degree G.Adj x.val+degree G.Adj (P.vertex 1)+
        degree G.Adj (P.vertex 2)+degree G.Adj y.val := by
      have a := minimum x.val
      have b := minimum (P.vertex 1)
      have c := minimum (P.vertex 2)
      have d := minimum y.val
      omega
    obtain ⟨multiple,gap⟩ := saturated G P absent (distinctIn x y different) x.property y.property
      (memberX xX).1 (memberY yY).1.symm noEdge (memberX xX).2 (memberY yY).2 inputs
    exact ⟨multiple,fun z w zx zy wx wy=>gap z w (distinctIn z x zx) (distinctIn z y zy)
      (distinctIn w x wx) (distinctIn w y wy)⟩
  have capX (y : Outside P) (yY : y∈Y) : (B X y).card≤16 := by
    by_contra! large
    have gap (x : Outside P) (mem : x∈B X y) : ((B X y).filter (fun z=>z≠x ∧ ¬R x z)).card≤1 := by
      apply Finset.card_le_one.mpr
      intro z hz w hw
      obtain ⟨xX,xy,noYX,_⟩ := Finset.mem_filter.mp mem
      have blank (t : Outside P) (ht : t∈(B X y).filter (fun z=>z≠x ∧ ¬R x z)) :
          t≠x ∧ t≠y ∧ ∀ r : Fin 4,¬G.Adj (beacon P 0 (by decide) x.val y.val r) t.val := by
        obtain ⟨base,tx,noXT⟩ := Finset.mem_filter.mp ht
        obtain ⟨tX,ty,noYT,_⟩ := Finset.mem_filter.mp base
        refine ⟨tx,ty,?_⟩
        intro r edge
        fin_cases r
        · exact noXT edge
        · exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
            P t.val t.property 0 1 rfl (memberX tX).1.symm edge.symm)
        · exact (memberX tX).2 edge.symm
        exact noYT edge
      obtain ⟨zx,zy,t1⟩ := blank z hz
      obtain ⟨wx,wy,t2⟩ := blank w hw
      exact (pair xX yY xy (fun e=>noYX e.symm)).2 z w zx zy wx wy t1 t2
    obtain ⟨C,sub,number,edges⟩ := choose_clique R symm loop 9 (B X y) (by omega) gap
    obtain ⟨x,xC⟩ := Finset.card_pos.mp (by omega : 0<C.card)
    have many : 2≤contacts P x.val := (Finset.mem_filter.mp (sub xC)).2.2.2
    obtain ⟨j,ne,hit⟩ := second_contact G P 0 x many
    exact clique_no_extra G P absent 0 j ne.symm C number
      (fun z zC=>(memberX (Finset.mem_filter.mp (sub zC)).1).1) edges x xC hit
  have capY (x : Outside P) (xX : x∈X) : (B Y x).card≤16 := by
    by_contra! large
    have gap (y : Outside P) (mem : y∈B Y x) : ((B Y x).filter (fun z=>z≠y ∧ ¬R y z)).card≤1 := by
      apply Finset.card_le_one.mpr
      intro z hz w hw
      obtain ⟨yY,yx,noXY,_⟩ := Finset.mem_filter.mp mem
      have blank (t : Outside P) (ht : t∈(B Y x).filter (fun z=>z≠y ∧ ¬R y z)) :
          t≠x ∧ t≠y ∧ ∀ r : Fin 4,¬G.Adj (beacon P 0 (by decide) x.val y.val r) t.val := by
        obtain ⟨base,ty,noYT⟩ := Finset.mem_filter.mp ht
        obtain ⟨tY,tx,noXT,_⟩ := Finset.mem_filter.mp base
        refine ⟨tx,ty,?_⟩
        intro r edge
        fin_cases r
        · exact noXT edge
        · exact (memberY tY).2 edge.symm
        · exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
            P t.val t.property 2 3 rfl edge.symm (memberY tY).1.symm)
        exact noYT edge
      obtain ⟨zx,zy,t1⟩ := blank z hz
      obtain ⟨wx,wy,t2⟩ := blank w hw
      exact (pair xX yY yx.symm noXY).2 z w zx zy wx wy t1 t2
    obtain ⟨C,sub,number,edges⟩ := choose_clique R symm loop 9 (B Y x) (by omega) gap
    obtain ⟨y,yC⟩ := Finset.card_pos.mp (by omega : 0<C.card)
    have many : 2≤contacts P y.val := (Finset.mem_filter.mp (sub yC)).2.2.2
    obtain ⟨j,ne,hit⟩ := second_contact G P 3 y many
    exact clique_no_extra G P absent 3 j ne.symm C number
      (fun z zC=>(memberY (Finset.mem_filter.mp (sub zC)).1).1) edges y yC hit
  let singles := Y.filter (fun z=>¬M z)
  have bridge : ∃ x∈X,∃ y∈Y,∃ z∈X,∃ w∈Y,x≠z ∧ y≠w ∧ x≠w ∧ R x y ∧ R y z ∧ R z w := by
    by_cases few : singles.card≤2
    · have many (x : Outside P) (xX : x∈X) : Y.card≤(Y.filter (R x)).card+19 := by
        have sub : Y.filter (fun z=>z≠x ∧ ¬R x z ∧ ¬M z)⊆singles := by
          intro z hz
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.2.2⟩
        exact count_good R M Y x (capY x xX) ((Finset.card_le_card sub).trans few)
      exact bridge_from_three R symm X Y sizeY (by omega) many
    have many (y : Outside P) (h : y∈singles) : X.card≤(X.filter (R y)).card+19 := by
      obtain ⟨yY,single⟩ := Finset.mem_filter.mp h
      have noMore : (X.filter (fun z=>z≠y ∧ ¬R y z ∧ ¬M z)).card≤2 := by
        have none : X.filter (fun z=>z≠y ∧ ¬R y z ∧ ¬M z)=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨xX,xy,noYX,noM⟩ := Finset.mem_filter.mp hx
          exact (pair xX yY xy (fun e=>noYX e.symm)).1.elim noM single
        simp [none]
      exact count_good R M X y (capX y yY) noMore
    obtain ⟨w,hw,z,zX,y,hy,x,xX,wy,zx,wx,wz,zy,yx⟩ :=
      bridge_from_three R symm singles X sizeX (by omega) many
    exact ⟨x,xX,y,(Finset.mem_filter.mp hy).1,z,zX,w,(Finset.mem_filter.mp hw).1,
      zx.symm,wy.symm,wx.symm,yx.symm,zy.symm,wz.symm⟩
  obtain ⟨x₁,x₁X,y₁,y₁Y,x₂,x₂X,y₂,y₂Y,x₁x₂,y₁y₂,x₁y₂,x₁y₁,y₁x₂,x₂y₂⟩ := bridge
  have nyx : y₁.val≠x₁.val := G.ne_of_adj x₁y₁.symm
  have nx₂x : x₂.val≠x₁.val := fun eq=>x₁x₂ (Subtype.ext eq.symm)
  have nx₂y : x₂.val≠y₁.val := G.ne_of_adj y₁x₂.symm
  have ny₂x : y₂.val≠x₁.val := fun eq=>x₁y₂ (Subtype.ext eq.symm)
  have ny₂y : y₂.val≠y₁.val := fun eq=>y₁y₂ (Subtype.ext eq.symm)
  have ny₂x₂ : y₂.val≠x₂.val := G.ne_of_adj x₂y₂.symm
  apply absent
  refine (odd29Path9FromList%) P 0 3 [P.vertex 0,x₁.val,y₁.val,x₂.val,y₂.val,P.vertex 3]
    (by decide) (by change 3<0+5;decide) (by change 0+5≤3+2;decide) ?_ rfl rfl rfl ?_
  · refine ⟨?_,.cons (memberX x₁X).1 (.cons x₁y₁
        (.cons y₁x₂ (.cons x₂y₂ (.cons (memberY y₂Y).1.symm (.single _)))))⟩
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

#print axioms extend
end Erdos556External.Odd29PathNine9Stock45
