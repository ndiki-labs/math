module
public meta import Lean.PrivateName
import all Even20ShortConnectivity
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.C38ShortConnectivity
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
universe u

macro "c38ShortFromList%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Erdos556External.PathExtension `Erdos556External.PathExtension.from_list))

macro "oldShortFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even20ShortConnectivity name.getId))

private theorem linked {V : Type u} [Fintype V] {p δ margin links : Nat} (G : SimpleGraph V)
    (minimum : ∀ w,δ≤degree G.Adj w) (enough : p+1<δ)
    (density : Fintype.card V+margin≤4*δ) (budget : 2*p+3<links+margin)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) (absent : ¬Extends P) (x y : Outside P)
    (distinct : x.val≠y.val) (first : G.Adj (P.vertex ⟨0,by omega⟩) x.val) (last : G.Adj y.val (P.vertex ⟨3,by omega⟩))
    (noCrossX : ¬G.Adj x.val (P.vertex ⟨2,by omega⟩)) (noCrossY : ¬G.Adj y.val (P.vertex ⟨1,by omega⟩)) :
    G.Adj x.val y.val := by
  classical
  by_contra noEdge
  let anchor := beacon P 0 (by omega) x.val y.val
  let R (r : Fin 4) (z : Outside P) := G.Adj (anchor r) z.val
  let A := Σ r : Fin 4,{z : Outside P // R r z}
  let Miss := {z : Outside P // ∀ r,¬R r z}
  have missesX (r : Fin 4) : ¬R r x := by
    fin_cases r
    · exact G.irrefl
    · intro e
      exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
        P x.val x.property ⟨0,by omega⟩ ⟨1,by omega⟩ rfl first.symm e.symm)
    · exact fun e=>noCrossX e.symm
    exact fun e=>noEdge e.symm
  have missesY (r : Fin 4) : ¬R r y := by
    fin_cases r
    · exact noEdge
    · exact fun e=>noCrossY e.symm
    · intro e
      exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
        P y.val y.property ⟨2,by omega⟩ ⟨3,by omega⟩ rfl e.symm last)
    exact G.irrefl
  have rows_unique (r s : Fin 4) (z : Outside P) (hr : R r z) (hs : R s z) : r=s := by
    by_contra ne
    have differentIndices : r.val≠s.val := fun v=>ne (Fin.ext v)
    by_cases increasing : r.val<s.val
    · exact absent (from_common_neighbor (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
        P 0 (by omega) x.val y.val distinct x.property y.property first last r s increasing
        z.val z.property hr hs)
    exact absent (from_common_neighbor (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P 0 (by omega) x.val y.val distinct x.property y.property first last s r (by omega)
      z.val z.property hs hr)
  let send : A ⊕ Miss → Outside P := Sum.elim (fun a=>a.2.val) Subtype.val
  have once : Function.Injective send := by
    rintro (⟨r,a⟩|a) (⟨s,b⟩|b) same
    · have vertices : a.val=b.val := same
      have equal : r=s := rows_unique r s a.val a.property (vertices ▸ b.property)
      subst s
      exact congrArg Sum.inl (congrArg (Sigma.mk r) (Subtype.ext vertices))
    · exact (b.property r ((show a.val=b.val from same) ▸ a.property)).elim
    · exact (a.property s ((show b.val=a.val from same.symm) ▸ b.property)).elim
    exact congrArg Sum.inr (Subtype.ext same)
  have count := Fintype.card_le_of_injective send once
  have members (r : Fin 4) : Fintype.card {z : Outside P // R r z}=outsideContacts P (anchor r) := rfl
  have four : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simp only [Fintype.card_sum,A,Fintype.card_sigma,members] at count
  simp [four,anchor,beacon] at count
  have countX : contacts P x.val+contacts P (P.vertex ⟨1,by omega⟩)≤p+2 := by
    by_contra! more
    exact absent (insert_one (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P 0 (by omega) x.val x.property first (by change p+3≤contacts P x.val+contacts P (P.vertex ⟨1,by omega⟩);omega))
  have countY : contacts P y.val+contacts P (P.vertex ⟨2,by omega⟩)≤p+2 := by
    by_contra! more
    exact absent (insert_one_right (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P 2 (by omega) y.val y.property last.symm (by change p+3≤contacts P y.val+contacts P (P.vertex ⟨2,by omega⟩);omega))
  have dx := degree_split P x.val
  have d1 := degree_split P (P.vertex ⟨1,by omega⟩)
  have d2 := degree_split P (P.vertex ⟨2,by omega⟩)
  have dy := degree_split P y.val
  have mX := minimum x.val
  have m1 := minimum (P.vertex ⟨1,by omega⟩)
  have m2 := minimum (P.vertex ⟨2,by omega⟩)
  have mY := minimum y.val
  have physical := card_outside P
  have cutBudget : p+Fintype.card Miss<links := by omega
  let kept : Fin (p+1) := ⟨1,by omega⟩
  let pivot := P.vertex kept
  let omitted := ((Finset.univ : Finset (Fin (p+1))).erase kept).map ⟨P.vertex,P.injective⟩
  let missValue (z : Miss) := z.val.val
  let cut : Set V := (omitted : Set V) ∪ Set.range missValue
  have cutCount : cut.ncard<links := by
    have missInj : Function.Injective missValue := fun _ _ equal=>Subtype.ext (Subtype.ext equal)
    have q := Set.ncard_union_le (omitted : Set V) (Set.range missValue)
    rw [Set.ncard_coe_finset,Set.ncard_range_of_injective missInj,Nat.card_eq_fintype_card] at q
    have size : omitted.card=p := by
      dsimp only [omitted]
      rw [Finset.card_map,Finset.card_erase_of_mem (Finset.mem_univ kept),Finset.card_univ,Fintype.card_fin]
      omega
    rw [size] at q
    exact q.trans_lt cutBudget
  let LeftRow (z : Outside P) := R 0 z ∨ R 1 z
  let RightRow (z : Outside P) := R 2 z ∨ R 3 z
  let Left (z : ↥cutᶜ) := z.val=pivot ∨ ∃ u : Outside P,u.val=z.val ∧ LeftRow u
  let Right (z : ↥cutᶜ) := ∃ u : Outside P,u.val=z.val ∧ RightRow u
  have incompatible (z : Outside P) (onLeft : LeftRow z) (onRight : RightRow z) : False := by
    obtain ⟨a,la,ra⟩ : ∃ a : Fin 4,a.val≤1 ∧ R a z :=
      onLeft.elim (fun h=>⟨0,by decide,h⟩) (fun h=>⟨1,by decide,h⟩)
    obtain ⟨b,lb,rb⟩ : ∃ b : Fin 4,2≤b.val ∧ R b z :=
      onRight.elim (fun h=>⟨2,by decide,h⟩) (fun h=>⟨3,by decide,h⟩)
    have same := congrArg Fin.val (rows_unique a b z ra rb)
    omega
  have sided (z : ↥cutᶜ) : Left z ∨ Right z := by
    by_cases keptHere : z.val=pivot
    · exact Or.inl (.inl keptHere)
    have fresh (i : Fin (p+1)) : P.vertex i≠z.val := by
      intro equal
      have ne : i≠kept := fun h=>keptHere (by simpa only [h] using equal.symm)
      exact z.property (Or.inl (Finset.mem_map.mpr ⟨i,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ i⟩,equal⟩))
    let out : Outside P := ⟨z.val,fresh⟩
    by_contra! missing
    have unavailable (r : Fin 4) : ¬R r out := by
      fin_cases r
      · exact fun h=>missing.1 (.inr ⟨out,rfl,.inl h⟩)
      · exact fun h=>missing.1 (.inr ⟨out,rfl,.inr h⟩)
      · exact fun h=>missing.2 ⟨out,rfl,.inl h⟩
      exact fun h=>missing.2 ⟨out,rfl,.inr h⟩
    exact z.property (Or.inr ⟨⟨out,unavailable⟩,rfl⟩)
  have separate (z : ↥cutᶜ) (onLeft : Left z) (onRight : Right z) : False := by
    obtain ⟨b,whereB,rightB⟩ := onRight
    rcases onLeft with atPivot|⟨a,whereA,leftA⟩
    · exact b.property kept (atPivot.symm.trans whereB.symm)
    have same : a=b := Subtype.ext (whereA.trans whereB.symm)
    exact incompatible a leftA (same.symm ▸ rightB)
  have noEdges (u v : ↥cutᶜ) (onLeft : Left u) (onRight : Right v) :
      ¬(G.induce cutᶜ).Adj u v := by
    intro edge
    obtain ⟨b,whereB,rightB⟩ := onRight
    rcases onLeft with atPivot|⟨a,whereA,leftA⟩
    · have leftB : R 1 b := by
        change G.Adj pivot b.val
        simpa only [←atPivot,whereB] using (show G.Adj u.val v.val from edge)
      exact incompatible b (.inr leftB) rightB
    have unequal (w : Miss) (q : ↥cutᶜ) : w.val.val≠q.val := by
      intro eq
      exact q.property (Or.inr ⟨w,eq⟩)
    have ux : x.val≠a.val := fun h=>unequal ⟨x,missesX⟩ u (h.trans whereA)
    have vx : x.val≠b.val := fun h=>unequal ⟨x,missesX⟩ v (h.trans whereB)
    have uy : y.val≠a.val := fun h=>unequal ⟨y,missesY⟩ u (h.trans whereA)
    have vy : y.val≠b.val := fun h=>unequal ⟨y,missesY⟩ v (h.trans whereB)
    exact (oldShortFact% Erdos556External.Even20ShortConnectivity.block_crossing) G pLong P absent x y a b
      distinct ux vx uy vy first last leftA rightB (by rwa [whereA,whereB])
  have inhabit (r : Fin 4) : ∃ z : ↥cutᶜ,∃ u : Outside P,u.val=z.val ∧ R r u := by
    have rowDegree := minimum (anchor r)
    have split := degree_split P (anchor r)
    have cap := contacts_bound P (anchor r)
    have positive : 0<Fintype.card {z : Outside P // R r z} := by rw [members];omega
    obtain ⟨z⟩ := Fintype.card_pos_iff.mp positive
    have notCut : z.val.val∉cut := by
      rintro (inside|⟨w,eq⟩)
      · obtain ⟨i,_,eq⟩ := Finset.mem_map.mp inside
        exact z.val.property i eq
      have same : w.val=z.val := Subtype.ext eq
      exact w.property r (same.symm ▸ z.property)
    exact ⟨⟨z.val.val,notCut⟩,z.val,rfl,z.property⟩
  obtain ⟨u,a,whereA,hu⟩ := inhabit 1
  obtain ⟨v,b,whereB,hv⟩ := inhabit 2
  obtain ⟨walk⟩ := (connected cut cutCount).preconnected u v
  have stays {a b : ↥cutᶜ} (route : (G.induce cutᶜ).Walk a b) : Left a → Left b := by
    induction route with
    | nil => exact id
    | @cons a b c edge suffix ih =>
      intro onLeft
      rcases sided b with hb|hb
      · exact ih hb
      exact (noEdges a b onLeft hb edge).elim
  exact separate v (stays walk (.inr ⟨a,whereA,.inr hu⟩)) ⟨b,whereB,.inl hv⟩

private theorem fan_cap {V : Type u} [Fintype V] {δ p margin : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (absent : ¬Extends P) (minimum : ∀ v,δ≤degree G.Adj v)
    (stock : 22≤δ) (roof : p≤13) (room : 6≤margin) (dense : Fintype.card V+margin≤4*δ)
    (i j : Fin (p+1)) (gap : j.val=i.val+2) :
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
      refine (c38ShortFromList%) P i j [P.vertex i,x.val.val,z.val.val,y.val.val,P.vertex j]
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
  have per (x : Fan) : δ-(p+2)/2≤Fintype.card {z : Outside P // G.Adj x.val.val z.val} := by
    have total := degree_split P x.val.val
    have inside := BicycleLengthBound.contacts_sparse G P absent x.val.val x.val.property
    have lower := minimum x.val.val
    change δ-(p+2)/2≤outsideContacts P x.val.val
    omega
  have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset Fan)) (fun x _=>per x)
  simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at sum
  change Fintype.card Fan≤4
  by_contra! large
  have low : 5*(δ-(p+2)/2)≤Fintype.card Fan*(δ-(p+2)/2) := Nat.mul_le_mul_right _ (by omega)
  have order := card_outside P
  omega

theorem extend {V : Type u} [Fintype V] {δ p margin links : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 22≤δ)
    (room : 6≤margin) (dense : Fintype.card V+margin≤4*δ) (budget : 2*p+3<links+margin)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) (roof : p≤13) : Extends P := by
  classical
  by_contra absent
  have joined (x y : Outside P) (different : x.val≠y.val)
      (first : G.Adj (P.vertex ⟨0,by omega⟩) x.val) (last : G.Adj y.val (P.vertex ⟨3,by omega⟩))
      (offX : ¬G.Adj x.val (P.vertex ⟨2,by omega⟩)) (offY : ¬G.Adj y.val (P.vertex ⟨1,by omega⟩)) :
      G.Adj x.val y.val :=
    linked G minimum (by omega) dense budget connected P pLong absent x y different first last offX offY
  have choose (i j : Fin (p+1)) (gap : j.val=i.val+2) (left : Bool) (used : Finset V)
      (usedSmall : used.card≤3) :
      let v := P.vertex (if left then i else j)
      let u := P.vertex (if left then j else i)
      ∃ x : Outside P,G.Adj v x.val ∧ ¬G.Adj x.val u ∧ x.val∉used := by
    dsimp only
    let v := P.vertex (if left then i else j)
    let u := P.vertex (if left then j else i)
    let Fan := {x : Outside P // G.Adj (P.vertex i) x.val ∧ G.Adj (P.vertex j) x.val}
    let A := {x : Outside P // G.Adj v x.val}
    by_contra! none
    have cap : Fintype.card Fan≤4 := fan_cap G P absent minimum stock roof room dense i j gap
    have hits (a : A) (other : G.Adj a.val.val u) : G.Adj (P.vertex i) a.val.val ∧ G.Adj (P.vertex j) a.val.val := by
      cases left
      · exact ⟨other.symm,a.property⟩
      · exact ⟨a.property,other.symm⟩
    let send (a : A) : Fan ⊕ ↥used :=
      if other : G.Adj a.val.val u then .inl ⟨a.val,hits a other⟩
      else .inr ⟨a.val.val,none a.val a.property other⟩
    have inj : Function.Injective send := by
      intro a b eq
      by_cases ha : G.Adj a.val.val u <;> by_cases hb : G.Adj b.val.val u
      · simp only [send,dite_eq_left ha,dite_eq_left hb,Sum.inl.injEq] at eq
        exact Subtype.ext (congrArg (fun x : Fan=>x.val) eq)
      · simp [send,ha,hb] at eq
      · simp [send,ha,hb] at eq
      simp only [send,dite_eq_right ha,dite_eq_right hb,Sum.inr.injEq] at eq
      exact Subtype.ext (Subtype.ext (congrArg (fun x : ↥used=>x.val) eq))
    have bound:=Fintype.card_le_of_injective send inj
    rw [Fintype.card_sum,Fintype.card_coe] at bound
    have enough:=minimum v
    have split := degree_split P v
    have cp := contacts_bound P v
    change outsideContacts P v≤Fintype.card Fan+used.card at bound
    omega
  obtain ⟨x₁,first,offX₁,_⟩ := choose ⟨0,by omega⟩ ⟨2,by omega⟩ rfl true ∅ (by simp)
  obtain ⟨y₁,a,offY₁,avoidY₁⟩ := choose ⟨1,by omega⟩ ⟨3,by omega⟩ rfl false {x₁.val} (by simp)
  obtain ⟨x₂,b,offX₂,avoidX₂⟩ := choose ⟨0,by omega⟩ ⟨2,by omega⟩ rfl true {x₁.val,y₁.val} (Finset.card_insert_le _ _ |>.trans (by simp))
  obtain ⟨y₂,last,offY₂,avoidY₂⟩ := choose ⟨1,by omega⟩ ⟨3,by omega⟩ rfl false {x₁.val,y₁.val,x₂.val}
    (Finset.card_insert_le _ _ |>.trans (by
      have h:=Finset.card_insert_le y₁.val {x₂.val}
      simp only [Finset.card_singleton] at h
      omega))
  have nyx : y₁.val≠x₁.val := by simpa using avoidY₁
  have nx₂x : x₂.val≠x₁.val := fun eq=>avoidX₂ (by simp [eq])
  have nx₂y : x₂.val≠y₁.val := fun eq=>avoidX₂ (by simp [eq])
  have ny₂x : y₂.val≠x₁.val := fun eq=>avoidY₂ (by simp [eq])
  have ny₂y : y₂.val≠y₁.val := fun eq=>avoidY₂ (by simp [eq])
  have ny₂x₂ : y₂.val≠x₂.val := fun eq=>avoidY₂ (by simp [eq])
  have firstLink:=joined x₁ y₁ nyx.symm first a.symm offX₁ offY₁
  have secondLink:=joined x₂ y₁ nx₂y b a.symm offX₂ offY₁
  have thirdLink:=joined x₂ y₂ ny₂x₂.symm b last.symm offX₂ offY₂
  apply absent
  refine (c38ShortFromList%) P ⟨0,by omega⟩ ⟨3,by omega⟩ [P.vertex ⟨0,by omega⟩,x₁.val,y₁.val,x₂.val,y₂.val,P.vertex ⟨3,by omega⟩]
    (by change 0<3;decide) (by change 3<0+5;omega) (by change 0+5≤3+2;omega) ?_ rfl rfl rfl ?_
  · refine ⟨?_,.cons first (.cons firstLink
        (.cons secondLink.symm (.cons thirdLink (.cons last.symm (.single _)))))⟩
    have endpoints : P.vertex ⟨0,by omega⟩≠P.vertex ⟨3,by omega⟩ :=
      fun eq=>by
        have h := congrArg Fin.val (P.injective eq)
        change 0=3 at h
        omega
    simp [List.nodup_cons,x₁.property,x₂.property,y₁.property,y₂.property,
      fun k=>(x₁.property k).symm,fun k=>(x₂.property k).symm,
      fun k=>(y₁.property k).symm,fun k=>(y₂.property k).symm,
      nyx.symm,nx₂x.symm,nx₂y.symm,ny₂x.symm,ny₂y.symm,ny₂x₂.symm]
    exact endpoints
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
end Erdos556External.C38ShortConnectivity
