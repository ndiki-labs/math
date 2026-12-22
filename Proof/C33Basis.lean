module
public meta import Lean.PrivateName
import all C36ShortFourRows
import all C36ShortBridgeRoute
import all C36ShortExceptionalBridge
import all Erdos556External.AdaptiveCutCaps
import all Erdos556External.FiniteBooleanRows
import all Odd27ShortBicycle9
import all Odd33CycleMixed
import all C36ShortConnectivity18
import all C36BicycleGrowth
import all Erdos556External.TriangleEvenCycle116
import all Erdos556External.OddAdaptivePathAdvance
import all Erdos556External.ActualCoreComponents
import all OddBipartiteLatePaths17
import all Erdos556External.OddAdaptiveBipartitePaths
import all OddSafeTriangleDeletionWithRoom
import all Odd22ShortBicycle8
import all OddLowFirstDeparture
import all Odd62ActualLayerStop

-- C33ShortFourRows
section
namespace Erdos556External.C33ShortFourRows
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open C36ShortFourRows (Left Right)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
universe u

macro "c33ShortFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even20ShortConnectivity name.getId))

private theorem room {p δ surplus missed : Nat} (roof : p≤15) (minimum : 23≤δ)
    (margin : 5≤surplus) (price : missed+surplus≤p+3) : (p+2)/2+missed<δ := by omega

/-- The four extension rows in the short-path argument have witnesses on each
side and every missed exterior vertex reaches a side. Connectivity of the actual
path complement produces a bridge across them through one or two missed vertices. -/
theorem find {V : Type u} [Fintype V] {p δ margin links : Nat} (G : SimpleGraph V)
    (minimum : ∀ w,δ≤degree G.Adj w) (stock : 23≤δ)
    (density : Fintype.card V+margin≤4*δ) (surplus : 5≤margin)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) (roof : p≤15) (cut : p+1<links)
    (absent : ¬Extends P) (x y : Outside P) (distinct : x.val≠y.val)
    (first : G.Adj (P.vertex ⟨0,by omega⟩) x.val) (last : G.Adj y.val (P.vertex ⟨3,by omega⟩))
    (noCrossX : ¬G.Adj x.val (P.vertex ⟨2,by omega⟩)) (noCrossY : ¬G.Adj y.val (P.vertex ⟨1,by omega⟩))
    (noEdge : ¬G.Adj x.val y.val) :
    let L := Left G P pLong x
    let R := Right G P pLong y
    (∃ a z b,L a ∧ (¬L z ∧ ¬R z) ∧ R b ∧ G.Adj a.val z.val ∧ G.Adj z.val b.val) ∨
    (∃ a z w b,L a ∧ (¬L z ∧ ¬R z) ∧ (¬L w ∧ ¬R w) ∧ R b ∧
      G.Adj a.val z.val ∧ G.Adj z.val w.val ∧ G.Adj w.val b.val) := by
  classical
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
  let L := Left G P pLong x
  let K := Right G P pLong y
  have leftCases (z : Outside P) : L z ↔ R 0 z ∨ R 1 z := Iff.rfl
  have rightCases (z : Outside P) : K z ↔ R 2 z ∨ R 3 z := Iff.rfl
  have differentSides (z : Outside P) (left : L z) (right : K z) : False := by
    obtain ⟨a,la,ra⟩ : ∃ a : Fin 4,a.val≤1 ∧ R a z :=
      ((leftCases z).1 left).elim (fun h=>⟨0,by decide,h⟩) (fun h=>⟨1,by decide,h⟩)
    obtain ⟨b,lb,rb⟩ : ∃ b : Fin 4,2≤b.val ∧ R b z :=
      ((rightCases z).1 right).elim (fun h=>⟨2,by decide,h⟩) (fun h=>⟨3,by decide,h⟩)
    have equal := congrArg Fin.val (rows_unique a b z ra rb)
    omega
  have readMiss (z : Outside P) (none : ¬L z ∧ ¬K z) (r : Fin 4) : ¬R r z := by
    have left := (leftCases z).not.mp none.1
    have right := (rightCases z).not.mp none.2
    fin_cases r
    · exact fun h=>left (Or.inl h)
    · exact fun h=>left (Or.inr h)
    · exact fun h=>right (Or.inl h)
    exact fun h=>right (Or.inr h)
  have missCard : Fintype.card {z // ¬L z ∧ ¬K z}≤Fintype.card Miss := by
    let f (z : {v // ¬L v ∧ ¬K v}) : Miss := ⟨z.val,readMiss z.val z.property⟩
    exact Fintype.card_le_of_injective f (fun _ _ equal=>Subtype.ext (congrArg (fun v : Miss=>v.val) equal))
  have price : Fintype.card {z // ¬L z ∧ ¬K z}+margin≤p+3 := by omega
  have existRow (r : Fin 4) : ∃ z,R r z := by
    have enough := minimum (anchor r)
    have equal := degree_split P (anchor r)
    have cap := contacts_bound P (anchor r)
    have nonempty : 0<Fintype.card {z : Outside P // R r z} := by rw [members];omega
    obtain ⟨z⟩ := Fintype.card_pos_iff.mp nonempty
    exact ⟨z.val,z.property⟩
  obtain ⟨a,leftA⟩ := existRow 1
  obtain ⟨b,rightB⟩ := existRow 2
  have omitX (z : Outside P) (assigned : L z ∨ K z) : x.val≠z.val := by
    intro equal
    have same : x=z := Subtype.ext equal
    subst z
    rcases assigned with left|right
    · exact ((leftCases x).1 left).elim (missesX 0) (missesX 1)
    exact ((rightCases x).1 right).elim (missesX 2) (missesX 3)
  have omitY (z : Outside P) (assigned : L z ∨ K z) : y.val≠z.val := by
    intro equal
    have same : y=z := Subtype.ext equal
    subst z
    rcases assigned with left|right
    · exact ((leftCases y).1 left).elim (missesY 0) (missesY 1)
    exact ((rightCases y).1 right).elim (missesY 2) (missesY 3)
  have noLink (u v : Outside P) (lu : L u) (rv : K v) (edge : G.Adj u.val v.val) : False :=
    (c33ShortFact% Erdos556External.Even20ShortConnectivity.block_crossing) G pLong P absent x y u v distinct
      (omitX u (Or.inl lu)) (omitX v (Or.inr rv)) (omitY u (Or.inl lu)) (omitY v (Or.inr rv)) first last lu rv edge
  let outsideSet : Set V := {v | ∀ i,P.vertex i≠v}
  have shape : outsideSetᶜ=Set.range P.vertex := by
    ext v
    simp [outsideSet,Set.mem_range]
  have outsideConnected : (GraphPathComponents.outsideGraph G P).Connected := by
    rw [GraphPathComponents.outsideGraph_eq_induce]
    have connectedOutside := connected outsideSetᶜ (by
      rw [shape,Set.ncard_range_of_injective P.injective,Nat.card_fin]
      exact cut)
    have connection (S : Set V) (equal : S=outsideSetᶜᶜ) : (G.induce S).Connected := by
      subst S
      exact connectedOutside
    exact connection outsideSet (compl_compl outsideSet).symm
  exact C36ShortRowBridge.find G minimum P absent L K differentSides
    ⟨a,Or.inr leftA⟩ ⟨b,Or.inl rightB⟩ (by simpa only [Nat.card_eq_fintype_card] using room roof stock surplus price) noLink outsideConnected

#print axioms find
end Erdos556External.C33ShortFourRows
end

-- C33ShortConnectivity
section
namespace Erdos556External.C33ShortConnectivity
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open Even47DetourIncidence
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

macro "c33ShortFromList%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Erdos556External.PathExtension `Erdos556External.PathExtension.from_list))

private theorem linked {V : Type u} [Fintype V] {p δ margin links : Nat} (G : SimpleGraph V)
    (minimum : ∀ w,δ≤degree G.Adj w) (stock : 23≤δ)
    (density : Fintype.card V+margin≤4*δ) (surplus : 5≤margin)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) (roof : p≤15) (cut : p+1<links)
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
  rcases C33ShortFourRows.find G minimum stock density surplus connected P pLong roof cut absent x y distinct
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
    (stock : 23≤δ) (roof : p≤15) (room : 5≤margin) (dense : Fintype.card V+margin≤4*δ)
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
      refine (c33ShortFromList%) P i j [P.vertex i,x.val.val,z.val.val,y.val.val,P.vertex j]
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

theorem extend_of_cut {V : Type u} [Fintype V] {δ p margin links : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 23≤δ)
    (room : 5≤margin) (dense : Fintype.card V+margin≤4*δ) (pathCut : p+1<links)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) (roof : p≤15) : C36PathGrowth.ExtendsShort P := by
  classical
  by_contra noGrowth
  have absent : ¬Extends P := fun extension=>noGrowth (C36PathGrowth.of_extends extension)
  have joined (x y : Outside P) (different : x.val≠y.val)
      (first : G.Adj (P.vertex ⟨0,by omega⟩) x.val) (last : G.Adj y.val (P.vertex ⟨3,by omega⟩))
      (offX : ¬G.Adj x.val (P.vertex ⟨2,by omega⟩)) (offY : ¬G.Adj y.val (P.vertex ⟨1,by omega⟩)) :
      G.Adj x.val y.val :=
    linked G minimum stock dense room connected P pLong roof pathCut noGrowth x y different first last offX offY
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
  refine (c33ShortFromList%) P ⟨0,by omega⟩ ⟨3,by omega⟩ [P.vertex ⟨0,by omega⟩,x₁.val,y₁.val,x₂.val,y₂.val,P.vertex ⟨3,by omega⟩]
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

theorem extend {V : Type u} [Fintype V] {δ p margin links : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 23≤δ)
    (room : 5≤margin) (dense : Fintype.card V+margin≤4*δ) (linksFloor : 17≤links)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) (roof : p≤15) : C36PathGrowth.ExtendsShort P :=
  extend_of_cut G minimum stock room dense (by omega) connected P pLong (by omega)

#print axioms extend_of_cut
#print axioms extend
end Erdos556External.C33ShortConnectivity
end

-- Odd16Ramp
section
/-! The shorter odd ramp, with its actual least-order induced core. -/
namespace Erdos556External.Odd16Ramp

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 8192

private def degrees : Array Nat := #[25, 24, 25, 25, 25, 25, 24, 24, 25, 26, 26, 26, 26, 24, 26, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 26, 25, 26, 26, 26, 26, 27, 27, 27, 27, 28, 29, 29, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 34, 34, 34, 34, 35]

def minimumDegree (m s : Nat) : Nat :=
  degrees[s-(4*m+1)]?.getD 0

def ceiling (m s : Nat) : Nat :=
  if s<4*m then AdaptiveCutCaps.cap m 13 s else
  4*m*m-2*m+1+((List.range (s-4*m)).map fun i=>minimumDegree m (4*m+1+i)-1).sum

theorem below_first {m s : Nat} (small : s<4*m) :
    ceiling m s=AdaptiveCutCaps.cap m 13 s := ite_eq_left small

theorem first (m : Nat) : ceiling m (4*m)=4*m*m-2*m+1 := by
  simp [ceiling]

theorem step (m s : Nat) (base : 4*m≤s) :
    ceiling m (s+1)=ceiling m s+(minimumDegree m (s+1)-1) := by
  have split : s+1-4*m=s-4*m+1 := by omega
  have same : 4*m+(1+(s-4*m))=s+1 := by omega
  simp only [ceiling,show ¬s+1<4*m by omega,show ¬s<4*m by omega,ite_false,split,
    List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
    List.sum_nil,Nat.add_zero,Nat.add_assoc,same]

theorem terminal_value : ceiling 16 129=2751 := by decide +kernel
theorem terminal : ceiling 16 (8*16+1)<2752 := by
  rw [show 8*16+1=129 by decide,terminal_value]
  decide

structure Core {N : Nat} (m : Nat) (G : Graph N) where
  vertices : List (Fin N)
  distinct : vertices.Nodup
  lower : 4*m≤vertices.length
  upper : vertices.length≤N
  above : ceiling m vertices.length<G.edgeCountIn vertices
  proper : ∀ xs : List (Fin N),xs.Nodup → xs.length<vertices.length →
    G.edgeCountIn xs≤ceiling m xs.length
  minimum : 4*m+1≤vertices.length → ∀ x∈vertices,
    minimumDegree m vertices.length≤G.degreeIn vertices x

theorem recruit {m : Nat} (lo : 16≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (density : ceiling m (8*m+1)<(colourGraph colour sym c).edgeCount) :
    Nonempty (Core m (colourGraph colour sym c)) := by
  classical
  let G := colourGraph colour sym c
  let P (s : Nat) := ∃ vertices : List (Fin (8*m+1)), vertices.Nodup ∧
      vertices.length=s ∧ ceiling m s<G.edgeCountIn vertices
  have found : ∃ s,P s := by
    refine ⟨8*m+1,List.finRange _,List.nodup_finRange _,List.length_finRange,?_⟩
    rw [G.edgeCountIn_finRange]
    exact density
  let s := Nat.find found
  obtain ⟨vertices,distinct,size,above⟩ := Nat.find_spec found
  change vertices.length=s at size
  change ceiling m s<G.edgeCountIn vertices at above
  have proper : ∀ xs : List (Fin (8*m+1)),xs.Nodup → xs.length<s →
      G.edgeCountIn xs≤ceiling m xs.length := by
    intro xs nodup shorter
    apply Nat.le_of_not_lt
    intro excess
    exact Nat.find_min found shorter ⟨xs,nodup,rfl,excess⟩
  have lower : 4*m≤s := by
    apply Nat.le_of_not_lt
    intro small
    have bound := AdaptiveCutCaps.actual_small_cap (C:=13) (by omega : 2≤m)
      colour sym c absence vertices distinct (by omega)
    rw [size,←below_first small] at bound
    exact (not_lt_of_ge bound) above
  have upper : vertices.length≤8*m+1 := by
    have placed := distinct.length_le_of_subset
      (show vertices⊆List.finRange (8*m+1) from fun _ _=>List.mem_finRange _)
    simpa only [List.length_finRange] using placed
  have minimum (later : 4*m+1≤s) (x : Fin (8*m+1)) (hx : x∈vertices) :
      minimumDegree m s≤G.degreeIn vertices x := by
    have pred : (vertices.erase x).length+1=s := by
      have nonempty := List.length_pos_of_mem hx
      rw [List.length_erase_of_mem hx,size]
      omega
    have erased := proper (vertices.erase x) (distinct.erase x) (by omega)
    have change' := step m (vertices.erase x).length (by omega)
    rw [pred] at change'
    have deletion := G.edgeCountIn_erase hx
    omega
  exact ⟨⟨vertices,distinct,by simpa only [size] using lower,upper,
    by simpa only [size] using above,by simpa only [size] using proper,
    by simpa only [size] using minimum⟩⟩


def pairs (s : Nat) : Nat := s*(s-1)/2

theorem pairs_eq (s : Nat) : pairs s=Nat.choose s 2 := by
  have h := InitialHereditaryCore.choose_twice s
  unfold pairs
  omega

private def capRows : Array Nat := #[993, 1017, 1040, 1064, 1088, 1112, 1136, 1159, 1182, 1206, 1231, 1256, 1281, 1306, 1329, 1354, 1377, 1400, 1423, 1446, 1469, 1492, 1515, 1538, 1562, 1586, 1610, 1635, 1659, 1684, 1709, 1734, 1759, 1785, 1811, 1837, 1863, 1890, 1918, 1946, 1975, 2004, 2033, 2062, 2091, 2120, 2150, 2180, 2210, 2240, 2270, 2301, 2332, 2363, 2394, 2425, 2457, 2489, 2521, 2553, 2585, 2618, 2651, 2684, 2717, 2751]

def fastCap (m s : Nat) : Nat :=
  if s<4*m then
    if s≤2*m then pairs s else pairs (2*m)+pairs (s-2*m+1)
  else if s≤129 then capRows[s-64]?.getD 0
  else ceiling m s

theorem fastCap_eq {m : Nat} (lo : 16≤m) (hi : m≤16) (s : Nat) :
    fastCap m s=ceiling m s := by
  by_cases small : s<4*m
  · rw [fastCap,ite_eq_left small,below_first small]
    by_cases tiny : s≤2*m
    · rw [ite_eq_left tiny,pairs_eq,AdaptiveCutCaps.cap_small tiny]
    rw [ite_eq_right tiny,pairs_eq,pairs_eq,AdaptiveCutCaps.cap_middle (by omega) (by omega)]
  rw [fastCap,ite_eq_right small]
  have eq : m=16 := by omega
  subst m
  by_cases before : s≤129
  · rw [ite_eq_left before]
    have checked : ∀ j : Fin 130,64≤j.val → capRows[j.val-64]?.getD 0=ceiling 16 j.val := by
      decide +kernel
    have lowerBound : 64≤s := by omega
    exact checked ⟨s,by omega⟩ lowerBound
  exact ite_eq_right before

#print axioms terminal
#print axioms recruit
end Erdos556External.Odd16Ramp
end

-- Odd16LateRows
section
namespace Erdos556External.Odd16LateRows

open Odd16Ramp FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def credit (m t s : Nat) : Nat := Nat.choose t 2-(Nat.choose s 2-ceiling m s)

def orderFloor (m s : Nat) : Nat := minimumDegree m s+1

private def linkRows : Array Nat := #[15, 16, 15, 15, 15, 16, 18, 18, 17, 16, 16, 16, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 21, 22, 18, 18, 21, 22, 23, 18, 21, 22, 23, 24, 21, 22, 23, 24, 25, 22, 23, 24, 25, 22]

def links (s : Nat) : Nat :=
  if 65≤s ∧ s≤129 then linkRows[s-65]?.getD 26 else 26

theorem links_range (s : Nat) : 15≤links s ∧ links s≤26 := by
  by_cases inside : 65≤s ∧ s≤129
  · have all : ∀ j : Fin 130, 65≤j.val →
        15≤linkRows[j.val-65]?.getD 26 ∧ linkRows[j.val-65]?.getD 26≤26 := by decide +kernel
    rw [links,ite_eq_left inside]
    exact all ⟨s,by omega⟩ inside.1
  simp [links,inside]

end Erdos556External.Odd16LateRows
end

-- Odd16CycleMixed
section
namespace Erdos556External.Odd16CycleMixed
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000

def Ordinary : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 130),
    Fintype.card V+1=s.val → 65≤s.val →
    (∀ v,Odd16Ramp.minimumDegree 16 s.val-1≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd16LateRows.links s.val-1 → (G.induce Dᶜ).Connected) →
    ∀ {p : Nat} (P : Path G.Adj (p+1)),16≤p → p≤30 → Extends P

def Triangle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 130),
    Fintype.card V=s.val → 65≤s.val →
    (∀ v,Odd16Ramp.minimumDegree 16 s.val≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd16LateRows.links s.val → (G.induce Dᶜ).Connected) →
    ∀ {t p : Nat} (T : OddBase G t) (B : Bicycle T p),2≤t → 102≤s.val →
    p+t+1<33 → Extends B.standardDeleted

end Erdos556External.Odd16CycleMixed
end

-- Odd16CycleOracle
section
namespace Erdos556External.Odd16LateDeparture
open SimpleGraph Erdos556 Erdos556.OddWindows GraphBicycles ActualOddBase
open TwoPathExtension (degree)
set_option autoImplicit false

def Guard {V : Type} (G : SimpleGraph V) : Prop :=
  (¬ ∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) →
    (∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z) → 102≤Nat.card V

def CycleOracle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    65≤Fintype.card V → Fintype.card V≤129 →
    (∀ v,Odd16Ramp.minimumDegree 16 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd16LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    Guard G →
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 33

end Erdos556External.Odd16LateDeparture
end

-- Odd16LateDeparture
section
open SimpleGraph Erdos556 Erdos556.OddWindows
namespace Erdos556External.Odd16LateDeparture
open TwoPathExtension (degree)
set_option autoImplicit false

def BipartiteAdvance : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    65≤Fintype.card V → Fintype.card V≤129 →
    (∀ v,Odd16Ramp.minimumDegree 16 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd16LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    ∀ part : V→Bool,(∀ x y,G.Adj x y→part x≠part y) →
    ∀ {p : Nat} (P : Erdos556.OddWindows.Path G.Adj (p+1)),3≤p → p≤29 → PathExtension.Extends P

end Erdos556External.Odd16LateDeparture
end

-- Odd16DegreeBook
section
namespace Erdos556External.Odd16DegreeBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem stock (s : Fin 130) (later : 65≤s.val) :
    24≤Odd16Ramp.minimumDegree 16 s.val ∧ s.val+8≤4*Odd16Ramp.minimumDegree 16 s.val := by
  have checked : ∀ j : Fin 130,65≤j.val →
      24≤Odd16Ramp.minimumDegree 16 j.val ∧ j.val+8≤4*Odd16Ramp.minimumDegree 16 j.val := by
    decide +kernel
  exact checked s later

theorem short_budget (s : Fin 130) (later : 65≤s.val) :
    18≤Odd16LateRows.links s.val ∨ s.val+24≤4*Odd16Ramp.minimumDegree 16 s.val := by
  have check : ∀ j : Fin 130, 65≤j.val →
      18≤Odd16LateRows.links j.val ∨ j.val+24≤4*Odd16Ramp.minimumDegree 16 j.val := by
    decide +kernel
  exact check s later

#print axioms short_budget
#print axioms stock
end Erdos556External.Odd16DegreeBook
end

-- C33AllConnectivity
section
namespace Erdos556External.C33AllConnectivity
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false

def Late : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 129) (sym : ∀ x y, colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 33 colour →
    ∀ K : Odd16Ramp.Core 16 (colourGraph colour sym c), 65≤K.vertices.length →
    ∀ D : Set {v : Fin 129 // v∈K.vertices}, D.ncard<Odd16LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected

end Erdos556External.C33AllConnectivity
end

-- Odd16BipartiteLatePaths8
section
/-! Adapted from Odd60BipartitePaths. Both seeding and extension consume a surplus of ten. Prescribe both ends of a path in the
actual late bipartition. Each extension preserves those endpoints
and the bipartite parity forces the increment to be two. -/
namespace Erdos556External.Odd16BipartiteLatePaths8

open SimpleGraph Erdos556.OddWindows BipartiteLayerTransport TwoPathExtension ActualCoreComponents PathExtension
set_option autoImplicit false
universe u

private theorem short_seed {V:Type u} [Fintype V] {δ:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (stock:4≤δ) (dense:Fintype.card V+8 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 3 → (G.induce Sᶜ).Connected)
    (part:V → Bool) (proper:∀a b,G.Adj a b → part a≠part b)
    (x y:V) (different:x≠y):
    ∃p:Nat,3 ≤ p ∧ p ≤ 6 ∧ ∃P:Path G.Adj (p+1),
      P.vertex ⟨0,by omega⟩=x ∧ P.vertex ⟨p,by omega⟩=y := by
  classical
  let D:Set V:={x,y}
  have count:D.ncard=2:=Set.ncard_pair different
  have minimum':∀z:↥(Dᶜ),δ-2 ≤ degree (G.induce Dᶜ).Adj z := by
    intro z
    have old:=minimum z.val
    have lost:=degree_after_deletion G D z
    simp only [TwoPathExtension.degree,←Nat.card_eq_fintype_card] at old lost ⊢
    omega
  have order:=complement_order D
  have dense':Fintype.card ↥(Dᶜ) < 4*(δ-2) := by
    simp only [←Nat.card_eq_fintype_card] at order dense ⊢
    omega
  have connected':(G.induce Dᶜ).Connected:=connected D (by omega)
  let X:={a:↥(Dᶜ) // G.Adj x a.val}
  let Y:={b:↥(Dᶜ) // G.Adj y b.val}
  have manyX:2 ≤ Fintype.card X := by
    have lost:=PrescribedBipartitePaths.neighbours_after_deletion G D x
    have old:=minimum x
    simp only [X,TwoPathExtension.degree,←Nat.card_eq_fintype_card] at old lost ⊢
    omega
  have manyY:2 ≤ Fintype.card Y := by
    have lost:=PrescribedBipartitePaths.neighbours_after_deletion G D y
    have old:=minimum y
    simp only [Y,TwoPathExtension.degree,←Nat.card_eq_fintype_card] at old lost ⊢
    omega
  obtain ⟨a⟩:Nonempty X:=Fintype.card_pos_iff.mp (by omega)
  have alternative : ∃ b : Y,b.val.val≠a.val.val := by
    by_contra! same
    have inj : Function.Injective (fun _ : Y=>(0 : Fin 1)) := by
      intro b c ignored
      exact Subtype.ext (Subtype.ext ((same b).trans (same c).symm))
    have small := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin] at small
    omega
  obtain ⟨b,unequal⟩ := alternative
  have distinct:a.val≠b.val:=by intro same;exact unequal (congrArg Subtype.val same).symm
  obtain ⟨q,bound,Q,first,last⟩:=BipartiteShortPaths.between (G.induce Dᶜ)
    minimum' dense' (fun z=>part z.val) (by intro s t edge;exact proper _ _ edge)
    connected' a.val b.val
  have positive:1 ≤ q := by
    by_contra absent
    have index:(⟨0,by omega⟩:Fin (q+1))=⟨q,by omega⟩:=Fin.ext (by omega)
    exact distinct (first.symm.trans ((congrArg Q.vertex index).trans last))
  let pool:List V:=(Finset.univ:Finset ↥(Dᶜ)).toList.map Subtype.val
  have outside:∀z∈pool,z∉D := by
    intro z member
    obtain ⟨w,_,same⟩:=List.mem_map.mp member
    exact same ▸ w.property
  let route:LayerRoutes.Route G.Adj pool q a.val.val b.val.val :=
    { path:=
        { vertex:=fun i=>(Q.vertex i).val
          injective:=by intro i j same;exact Q.injective (Subtype.ext same)
          step:=by intro i;exact Q.step i }
      starts:=congrArg Subtype.val first
      ends:=congrArg Subtype.val last
      inside:=by intro i;exact List.mem_map.mpr ⟨Q.vertex i,by simp,rfl⟩ }
  have xFresh:x∉pool:=fun h=>outside x h (by simp [D])
  have yFresh:y∉x::pool := by
    intro member
    rcases List.mem_cons.mp member with same|old
    · exact different same.symm
    · exact outside y old (by simp [D])
  let framed:=(route.prepend x xFresh a.property).append y yFresh b.property.symm
  exact ⟨q+1+1,by omega,by omega,framed.path,framed.starts,framed.ends⟩

theorem exact_path {V : Type} [Fintype V] {δ target : Nat} (G : SimpleGraph V)
    (surplus : Fintype.card V+8≤4*δ) (stock:4≤δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<3 → (G.induce Sᶜ).Connected)
    (part : V→Bool) (proper : ∀ x y,G.Adj x y → part x≠part y)
    (lo : 6≤target) (hi : target≤31)
    (x y : V) (different : x≠y) (wanted : parity (part x) (part y) target)
    (advance : ∀ {k : Nat} (Q : Path G.Adj (k+1)),3≤k → k≤29 → Extends Q) :
    ∃ R : Path G.Adj (target+1),R.vertex ⟨0,by omega⟩=x ∧ R.vertex ⟨target,by omega⟩=y := by
  classical
  obtain ⟨p,pLow,pHigh,P,first,last⟩ :=
    short_seed G minimum stock surplus connected part proper x y different
  have go : ∀ d k : Nat,target-k=d → 3≤k → k≤target →
      ∀ Q : Path G.Adj (k+1), Q.vertex ⟨0,by omega⟩=x → Q.vertex ⟨k,by omega⟩=y →
        ∃ R : Path G.Adj (target+1),R.vertex ⟨0,by omega⟩=x ∧ R.vertex ⟨target,by omega⟩=y := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro k distance long fits Q starts ends
      by_cases atTarget : k=target
      · subst k
        exact ⟨Q,starts,ends⟩
      have beforeParity := BipartiteShortPaths.path_parity G part proper Q
      rw [starts,ends] at beforeParity
      have smaller : k≤29 := by
        unfold parity at beforeParity wanted
        omega
      obtain ⟨step,positive,two,R,head,tail⟩ := advance Q long smaller
      have afterParity := BipartiteShortPaths.path_parity G part proper R
      rw [head,tail,starts,ends] at afterParity
      unfold parity at beforeParity afterParity wanted
      have increment : step=2 := by omega
      subst step
      have below : k+2≤target := by omega
      exact ih (target-(k+2)) (by omega) (k+2) rfl (by omega) below R
        (head.trans starts) (tail.trans ends)
  exact go (target-p) p rfl pLow (by omega) P first last

#print axioms exact_path

end Erdos556External.Odd16BipartiteLatePaths8
end

-- C33MixedOracle
section
namespace Erdos556External.Odd16CycleMixed
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000

macro "c33RootShortExtension%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TriangleEvenCycle116
    `Erdos556External.TriangleEvenCycle116.short_extension))

macro "c33RootNoTriangle%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.no_triangle))

private theorem advance {V : Type} [Fintype V] (G : SimpleGraph V) (ordinary : Ordinary) (triangle : Triangle) (s : Fin 130)
    (order : Fintype.card V=s.val) (lo : 65≤s.val)
    (minimum : ∀ v,Odd16Ramp.minimumDegree 16 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd16LateRows.links s.val → (G.induce Dᶜ).Connected)
    (guard : (∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z) → 102≤s.val)
      {t p : Nat} (T : OddBase G t) (B : Bicycle T p) (before : p+t+1<33) :
    ∃ d : Nat,1≤d ∧ p+t+1+d≤34 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal : Maximal B := fun d one two witness=>absent ⟨d,one,by omega,witness⟩
  have positive := T.positive
  by_cases tri : t=1
  swap
  · exact B.nonextendible maximal (triangle G s order lo minimum connected T B (by omega) (guard (c33RootNoTriangle% G T (by omega))) before)
  subst t
  let δ := Odd16Ramp.minimumDegree 16 s.val
  let k := Odd16LateRows.links s.val
  have linksLow : 15≤k := (Odd16LateRows.links_range s.val).1
  let D := T.deleted
  let H := G.induce Dᶜ
  have size := complement_order D
  have count : D.ncard=1 := odd35DeletedOrder% T
  have remaining (v : ↥(Dᶜ)) : δ-1≤degree H.Adj v := by
    have old : δ≤degree G.Adj v.val := minimum v.val
    have lost := degree_after_deletion G D v
    change degree G.Adj v.val≤degree H.Adj v+D.ncard at lost
    omega
  have linked := CoupledPathComponents.connected_after_deletion G (k:=k-1)
    (allowance:=1) (fun E few=>connected E (by
      change E.ncard<k-1+1 at few
      change E.ncard<k
      omega)) D (by omega)
  have books := Odd16DegreeBook.stock s lo
  change 24≤δ ∧ s.val+8≤4*δ at books
  by_cases short : p≤15
  · have step : C36PathGrowth.ExtendsShort B.standardDeleted := by
      rcases Odd16DegreeBook.short_budget s lo with known | rich
      · have payment : Fintype.card ↥(Dᶜ)+5≤4*(δ-1) := by omega
        exact C33ShortConnectivity.extend H remaining (by omega) (by decide : 5≤5)
          payment (by dsimp [k];omega) linked B.standardDeleted B.long (by omega)
      have longer := c33RootShortExtension% H remaining B.standardDeleted B.long (by omega)
        (by dsimp [δ];omega)
      exact C36PathGrowth.of_extends longer
    obtain ⟨b,positive,small,⟨grown⟩⟩ := C36BicycleGrowth.fixed_base T B step
    apply absent
    refine ⟨b,positive,by omega,1,p+b,T,⟨grown⟩,?_⟩
    omega
  exact B.nonextendible maximal (ordinary H s (by omega) lo remaining linked
    B.standardDeleted (by omega) (by omega))

theorem oracle (ordinary : Ordinary) (triangle : Triangle) {V : Type} [Fintype V] (G : SimpleGraph V) (lower : 65≤Fintype.card V) (upper : Fintype.card V≤129)
    (minimum : ∀ v,Odd16Ramp.minimumDegree 16 (Fintype.card V)≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd16LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected)
    (guard : Odd16LateDeparture.Guard G) :
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 33 := by
  classical
  by_cases bip : ∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b
  · exact Or.inl bip
  by_cases cycle : (labelled G).HasCycleLength 33
  · exact Or.inr cycle
  let s : Fin 130 := ⟨Fintype.card V,by omega⟩
  have lo : 65≤s.val := lower
  obtain ⟨stock,enough⟩ := Odd16DegreeBook.stock s lo
  change 24≤Odd16Ramp.minimumDegree 16 (Fintype.card V) at stock
  change Fintype.card V+8≤4*Odd16Ramp.minimumDegree 16 (Fintype.card V) at enough
  have linksLow := (Odd16LateRows.links_range (Fintype.card V)).1
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  obtain ⟨p,pBound,⟨B⟩⟩ := Odd22ShortBicycle8.short_bicycle G minimum (by omega) enough
    (fun S few=>connected S (by omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have startBound : start≤33+1 := by have cap := T.small;dsimp [start];omega
  let n := Nat.findGreatest (HasLength G) 34
  have atMost : n≤34 := Nat.findGreatest_le _
  have found : HasLength G n := Nat.findGreatest_spec startBound initial
  have atLeast : 33≤n := by
    by_contra! small
    obtain ⟨t',p',T',⟨B'⟩,equal⟩ := found
    obtain ⟨d,positive,below,after⟩ := advance G ordinary triangle s rfl lo minimum connected (fun h=>by simpa only [s,Nat.card_eq_fintype_card] using guard bip h) T' B' (by omega)
    have largest : p'+t'+1+d≤n := Nat.le_findGreatest below after
    omega
  obtain ⟨t',p',T',⟨B'⟩,equal⟩ := found
  have cycles := BicycleCyclePair.cycles T' B'
  right
  rcases (show n=33 ∨ n=34 by omega) with hit | extra
  · simpa only [equal,hit] using cycles.2
  · have exactLength : p'+t'=33 := by omega
    simpa only [exactLength] using cycles.1

end Erdos556External.Odd16CycleMixed
end

-- TeamC33Assembly
section
namespace Erdos556External.TeamC33Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def ContactBound : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 129) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 33 colour →
    ∀ K : Odd16Ramp.Core 16 (colourGraph colour sym c), 65≤K.vertices.length →
    Odd16LateDeparture.Guard ((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈K.vertices})

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 129) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 33 colour →
    ∀ (vertices : List (Fin 129)), vertices.Nodup → 65≤vertices.length →
      (∀ v∈vertices,Odd16Ramp.minimumDegree 16 vertices.length≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 129 // v∈vertices},D.ncard<Odd16LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd16LateDeparture.Guard ((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}) →
      Odd62ActualLayerStop.InitialData (m:=16) colour c

def Connectivity : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 129) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 33 colour →
    ∀ K : Odd16Ramp.Core 16 (colourGraph colour sym c), 65≤K.vertices.length →
    ∀ D : Set {v : Fin 129 // v∈K.vertices},D.ncard<Odd16LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected

theorem connect (late : C33AllConnectivity.Late) : Connectivity := late

def Departure : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 129) (symmetric : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 33 colour → 2752≤(colourGraph colour symmetric c).edgeCount →
    Odd62ActualLayerStop.InitialData (m:=16) colour c

theorem departure (contact : ContactBound) (connectivity : Connectivity) (lateDeparture : LateDeparture) : Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd16Ramp.recruit (by decide : 16≤16) colour sym c absence
    (Odd16Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=64
  · have enough := K.above
    rw [show K.vertices.length=4*16 from first,Odd16Ramp.first] at enough
    exact OddLowFirstDeparture.from_first_order (by decide : 15≤16) (by decide : 16≤16)
      colour sym c absence K.vertices K.distinct first (by omega)
  have later : 65≤K.vertices.length := by have low := K.lower; omega
  exact lateDeparture colour sym c absence K.vertices K.distinct later (K.minimum later)
    (connectivity colour sym c absence K later) (contact colour sym c absence K later)

#print axioms departure
end Erdos556External.TeamC33Assembly
end

-- C33LateDeparture
section
namespace Erdos556External.Odd16LateDeparture

open SimpleGraph Erdos556 RamseyC9 ActualCoreComponents
open Erdos556.OddWindows GraphBicycles ActualOddBase BipartiteLayerTransport
open TwoPathExtension (degree)
open ActualInitialPaths (sides mem_sides sides_distinct sides_apart sides_cover sides_length)
set_option autoImplicit false

theorem from_family (advance : BipartiteAdvance) (oracle : CycleOracle) : TeamC33Assembly.LateDeparture := by
  intro colour sym c absence vertices distinct later minimum connected guard
  classical
  let V := {v : Fin 129 // v∈vertices}
  let G : SimpleGraph V :=
    (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce {v | v∈vertices}
  let δ := Odd16Ramp.minimumDegree 16 vertices.length
  have card : Fintype.card V=vertices.length := family_order vertices distinct
  have order : 65≤Fintype.card V := by omega
  have upper : vertices.length≤129 := by
    have into : vertices⊆List.finRange 129 := fun _ _=>List.mem_finRange _
    simpa only [List.length_finRange] using distinct.length_le_of_subset into
  have maxOrder : Fintype.card V≤129 := by omega
  have books := Odd16DegreeBook.stock ⟨vertices.length,by omega⟩ later
  have enoughMargin : Fintype.card V+8≤4*δ := by rw [card];exact books.2
  have minDeg (v : V) : δ≤degree G.Adj v := by
    have same : degree G.Adj v=(colourGraph colour sym c).degreeIn vertices v.val := by
      refine Eq.trans ?_ (family_degree _ vertices distinct v)
      exact Fintype.card_congr (Equiv.refl _)
    rw [same]
    exact minimum v.val v.property
  have conn (D : Set V) (few : D.ncard<Odd16LateRows.links vertices.length) : (G.induce Dᶜ).Connected :=
    connected D few
  have oracleDeg (v : V) : Odd16Ramp.minimumDegree 16 (Fintype.card V)≤degree G.Adj v := by
    rw [card]
    exact minDeg v
  have oracleConn (D : Set V) (few : D.ncard<Odd16LateRows.links (Fintype.card V)) :
      (G.induce Dᶜ).Connected := by
    rw [card] at few
    exact conn D few
  rcases oracle G order maxOrder oracleDeg oracleConn guard with ⟨part,proper⟩|cycle
  · let initial := sides vertices part
    refine ⟨initial,?_,sides_distinct vertices distinct part,sides_apart vertices part,?_,?_⟩
    · intro i j x hx y hy different target targetLower roof wanted
      obtain ⟨vx,lx⟩ := (mem_sides vertices part i x).mp hx
      obtain ⟨vy,ly⟩ := (mem_sides vertices part j y).mp hy
      let xH : V := ⟨x,vx⟩
      let yH : V := ⟨y,vy⟩
      have realParity : parity (part xH) (part yH) target := by
        simpa only [xH,yH,lx,ly] using wanted
      have atLeast := (Odd16LateRows.links_range vertices.length).1
      obtain ⟨P,first,last⟩ := Odd16BipartiteLatePaths8.exact_path G enoughMargin (by have h := books.1; omega) minDeg
        (fun D few=>conn D (few.trans_le (by omega))) part proper
        targetLower (by omega) xH yH (fun same=>different (congrArg Subtype.val same)) realParity
        (advance G order maxOrder oracleDeg oracleConn part proper)
      exact ⟨{
        path := {
          vertex := fun k => (P.vertex k).val
          injective := fun _ _ same => P.injective (Subtype.ext same)
          step := fun k => (P.step k).2 }
        starts := congrArg Subtype.val first
        ends := congrArg Subtype.val last
        inside := fun k => sides_cover vertices part (P.vertex k) }⟩
    · intro i x hx y hy different edge
      obtain ⟨vx,lx⟩ := (mem_sides vertices part i x).mp hx
      obtain ⟨vy,ly⟩ := (mem_sides vertices part i y).mp hy
      have actual : G.Adj ⟨x,vx⟩ ⟨y,vy⟩ := ⟨different,edge⟩
      exact proper _ _ actual (lx.trans ly.symm)
    change 4*16-1≤(pool (sides vertices part)).length
    rw [sides_length]
    omega
  exfalso
  apply absence
  obtain ⟨rim,distinct,edges⟩ := cycle
  let e := Fintype.equivFin V
  let label : Fin (Fintype.card V) → Fin 129 := Subtype.val ∘ e.symm
  refine ⟨label ∘ rim,(Subtype.val_injective.comp e.symm.injective).comp distinct,c,?_⟩
  intro i
  exact (edges i).2

#print axioms from_family
end Erdos556External.Odd16LateDeparture
end
