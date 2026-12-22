module
public meta import Lean.PrivateName
import all C38ShortConnectivity
import all C36ShortRowBridge

namespace Erdos556External.C36ShortFourRows
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
universe u

macro "c36ShortFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even20ShortConnectivity name.getId))

def Left {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (long : 3≤p) (x z : Outside P) : Prop :=
  G.Adj x.val z.val ∨ G.Adj (P.vertex ⟨1,by omega⟩) z.val

def Right {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (long : 3≤p) (y z : Outside P) : Prop :=
  G.Adj (P.vertex ⟨2,by omega⟩) z.val ∨ G.Adj y.val z.val

/-- The four extension rows in the short-path argument have witnesses on each
side and every missed exterior vertex reaches a side. Connectivity of the actual
path complement produces a bridge across them through one or two missed vertices. -/
theorem find {V : Type u} [Fintype V] {p δ margin links : Nat} (G : SimpleGraph V)
    (minimum : ∀ w,δ≤degree G.Adj w) (stock : 26≤δ)
    (density : Fintype.card V+margin≤4*δ) (surplus : 5≤margin)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) (roof : p≤17) (cut : p+1<links)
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
    (c36ShortFact% Erdos556External.Even20ShortConnectivity.block_crossing) G pLong P absent x y u v distinct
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
    ⟨a,Or.inr leftA⟩ ⟨b,Or.inl rightB⟩ (by simpa only [Nat.card_eq_fintype_card] using C36ShortRowBridge.room roof stock surplus price) noLink outsideConnected

#print axioms find
end Erdos556External.C36ShortFourRows
