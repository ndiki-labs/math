module
public meta import Lean.PrivateName
import all C36ShortBridgeRoute
import all C36ShortExceptionalBridge
import all C32ShortFourRows

namespace Erdos556External.C32ShortConnectivity
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open Even47DetourIncidence
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

macro "c32ShortFromList%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Erdos556External.PathExtension `Erdos556External.PathExtension.from_list))

private theorem linked {V : Type u} [Fintype V] {p δ margin links : Nat} (G : SimpleGraph V)
    (minimum : ∀ w,δ≤degree G.Adj w) (stock : 22≤δ)
    (density : Fintype.card V+margin≤4*δ) (surplus : 1≤margin)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) (roof : p≤12) (cut : p+1<links)
    (noGrowth : ¬C36PathGrowth.ExtendsShort P) (x y : Outside P) (distinct : x.val≠y.val)
    (first : G.Adj (P.vertex 0) x.val) (last : G.Adj y.val (P.vertex ⟨3,by omega⟩))
    (noCrossX : ¬G.Adj x.val (P.vertex ⟨2,by omega⟩)) (noCrossY : ¬G.Adj y.val (P.vertex ⟨1,by omega⟩)) :
    G.Adj x.val y.val := by
  by_contra noEdge
  have absent : ¬Extends P := fun extension=>noGrowth (C36PathGrowth.of_extends extension)
  let L := C36ShortFourRows.Left G P pLong x
  let R := C36ShortFourRows.Right G P pLong y
  let anchor := beacon P 0 (by omega) x.val y.val
  have separated (z : Outside P) (left : L z) (right : R z) : False := by
    obtain ⟨i,lo,li⟩ : ∃ i : Fin 4,i.val≤1 ∧ G.Adj (anchor i) z.val :=
      left.elim (fun e=>⟨0,by decide,e⟩) (fun e=>⟨1,by decide,e⟩)
    obtain ⟨j,hi,rj⟩ : ∃ j : Fin 4,2≤j.val ∧ G.Adj (anchor j) z.val :=
      right.elim (fun e=>⟨2,by decide,e⟩) (fun e=>⟨3,by decide,e⟩)
    exact absent (from_common_neighbor (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P 0 (by omega) x.val y.val distinct x.property y.property first last i j (by omega)
      z.val z.property li rj)
  have xMiss : ¬L x ∧ ¬R x := by
    constructor
    · intro hit
      rcases hit with xx|px
      · exact G.irrefl xx
      exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
        P x.val x.property 0 ⟨1,by omega⟩ rfl first.symm px.symm)
    intro hit
    exact hit.elim (fun e=>noCrossX e.symm) (fun e=>noEdge e.symm)
  have yMiss : ¬L y ∧ ¬R y := by
    constructor
    · intro hit
      exact hit.elim noEdge (fun e=>noCrossY e.symm)
    intro hit
    rcases hit with py|yy
    · exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
        P y.val y.property ⟨2,by omega⟩ ⟨3,by omega⟩ rfl py.symm last)
    exact G.irrefl yy
  have awayX (a : Outside P) (hit : L a ∨ R a) : x.val≠a.val := by
    intro equal
    have same : x=a := Subtype.ext equal
    subst a
    exact hit.elim xMiss.1 xMiss.2
  have awayY (a : Outside P) (hit : L a ∨ R a) : y.val≠a.val := by
    intro equal
    have same : y=a := Subtype.ext equal
    subst a
    exact hit.elim yMiss.1 yMiss.2
  have leftMiss {a z : Outside P} (la : L a) (mz : ¬L z ∧ ¬R z) : a.val≠z.val := by
    intro equal
    exact mz.1 ((Subtype.ext equal : a=z) ▸ la)
  have rightMiss {z b : Outside P} (mz : ¬L z ∧ ¬R z) (rb : R b) : z.val≠b.val := by
    intro equal
    exact mz.2 ((Subtype.ext equal : z=b).symm ▸ rb)
  have leftRight {a b : Outside P} (la : L a) (rb : R b) : a.val≠b.val := by
    intro equal
    exact separated a la ((Subtype.ext equal : a=b).symm ▸ rb)
  have xAvoidRight {w b : Outside P} (rb : R b) (wb : G.Adj w.val b.val) : x.val≠w.val := by
    intro equal
    exact separated b (Or.inl (equal.symm ▸ wb)) rb
  have yAvoidLeft {a z : Outside P} (la : L a) (az : G.Adj a.val z.val) : y.val≠z.val := by
    intro equal
    exact separated a la (Or.inr (equal.symm ▸ az.symm))
  rcases C32ShortFourRows.find G minimum stock density surplus connected P pLong roof cut absent x y distinct
    first last noCrossX noCrossY noEdge with ⟨a,z,b,la,mz,rb,az,zb⟩|⟨a,z,w,b,la,mz,mw,rb,az,zw,wb⟩
  · apply noGrowth
    refine C36ShortBridgeRoute.one G P pLong x y a z b distinct first last la rb ?_ ?_
      (leftMiss la mz) (leftRight la rb) (rightMiss mz rb) az zb
    · intro q mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with h|h|h <;> rw [h]
      · exact awayX a (Or.inl la)
      · exact xAvoidRight rb zb
      exact awayX b (Or.inr rb)
    intro q mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h <;> rw [h]
    · exact awayY a (Or.inl la)
    · exact yAvoidLeft la az
    exact awayY b (Or.inr rb)
  have xw := xAvoidRight rb wb
  have yz := yAvoidLeft la az
  have xa := awayX a (Or.inl la)
  have xb := awayX b (Or.inr rb)
  have ya := awayY a (Or.inl la)
  have yb := awayY b (Or.inr rb)
  apply noGrowth
  by_cases ex : x.val=z.val
  · have same : x=z := Subtype.ext ex
    subst z
    exact C36ShortExceptionalBridge.from_x G P pLong x y w b distinct first last rb xb
      (fun eq=>noEdge (eq ▸ zw)) yb.symm zw wb
  by_cases ey : y.val=w.val
  · have same : y=w := Subtype.ext ey
    subst w
    exact C36ShortExceptionalBridge.to_y G P pLong x y a z distinct first last la xa ex ya.symm az zw
  refine C36ShortBridgeRoute.two G P pLong x y a z w b distinct first last la rb ?_ ?_
    (leftMiss la mz) (leftRight la rb) (rightMiss mz rb) (leftMiss la mw) (G.ne_of_adj zw) (rightMiss mw rb) az zw wb
  · intro q mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h <;> rw [h]
    · exact xa
    · exact ex
    · exact xw
    exact xb
  intro q mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h <;> rw [h]
  · exact ya
  · exact yz
  · exact ey
  exact yb

private theorem fan_cap {V : Type u} [Fintype V] {δ p margin : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (absent : ¬Extends P) (minimum : ∀ v,δ≤degree G.Adj v)
    (stock : 22≤δ) (roof : p≤12) (room : 1≤margin) (dense : Fintype.card V+margin≤4*δ)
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
      refine (c32ShortFromList%) P i j [P.vertex i,x.val.val,z.val.val,y.val.val,P.vertex j]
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

private theorem extend_with_link {V : Type u} [Fintype V] {δ p margin : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 22≤δ)
    (room : 1≤margin) (dense : Fintype.card V+margin≤4*δ)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) (roof : p≤12)
    (join : ¬C36PathGrowth.ExtendsShort P → ∀ (x y : Outside P),x.val≠y.val →
      G.Adj (P.vertex ⟨0,by omega⟩) x.val → G.Adj y.val (P.vertex ⟨3,by omega⟩) →
      ¬G.Adj x.val (P.vertex ⟨2,by omega⟩) → ¬G.Adj y.val (P.vertex ⟨1,by omega⟩) →
      G.Adj x.val y.val) : C36PathGrowth.ExtendsShort P := by
  classical
  by_contra noGrowth
  have absent : ¬Extends P := fun extension=>noGrowth (C36PathGrowth.of_extends extension)
  have joined := join noGrowth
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
    have cp : contacts P v≤p :=
      contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) P (if left then i else j)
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
  refine (c32ShortFromList%) P ⟨0,by omega⟩ ⟨3,by omega⟩ [P.vertex ⟨0,by omega⟩,x₁.val,y₁.val,x₂.val,y₂.val,P.vertex ⟨3,by omega⟩]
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

theorem extend_of_cut {V : Type u} [Fintype V] {δ p margin links : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 22≤δ)
    (room : 1≤margin) (dense : Fintype.card V+margin≤4*δ) (pathCut : p+1<links)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) (roof : p≤12) : C36PathGrowth.ExtendsShort P :=
  extend_with_link G minimum stock room dense P pLong roof (fun noGrowth x y different first last offX offY =>
    linked G minimum stock dense room connected P pLong roof pathCut noGrowth x y different first last offX offY)

macro "c32HistoricalLink%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Even20ShortConnectivity `Erdos556External.Even20ShortConnectivity.linked))

theorem extend_of_budget {V : Type u} [Fintype V] {δ p margin links : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 22≤δ)
    (room : 1≤margin) (dense : Fintype.card V+margin≤4*δ) (budget : 2*p+4<links+margin)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) (roof : p≤12) : C36PathGrowth.ExtendsShort P :=
  extend_with_link G minimum stock room dense P pLong roof (fun noGrowth x y different first last offX offY =>
    (c32HistoricalLink%) G minimum (by omega) dense budget connected P pLong
      (fun extension=>noGrowth (C36PathGrowth.of_extends extension))
      x y different first last offX offY)

theorem extend {V : Type u} [Fintype V] {δ p margin links : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 22≤δ)
    (room : 1≤margin) (dense : Fintype.card V+margin≤4*δ) (linksFloor : 14≤links)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) (roof : p≤12) : C36PathGrowth.ExtendsShort P :=
  extend_of_cut G minimum stock room dense (by omega) connected P pLong (by omega)

#print axioms extend_of_cut
#print axioms extend_of_budget
#print axioms extend
end Erdos556External.C32ShortConnectivity
