module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence
import all Odd39FiveDetour
import all Odd36FiveDetourRecruit
import all Odd36FiveThreeContacts
import all OddFourWindowCharges

/-! Private Erdős #556 collaboration under Christian Hissibini.
The ordinary five-edge exterior detour with surplus fourteen. -/
namespace Erdos556External.Odd36FiveDetour

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "odd37FiveIncidence%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

macro "fivePrior%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39FiveDetour name.getId))

private theorem two_missing {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 6)
    (i j k : Fin 6) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (a : ¬G.Adj (Q.vertex i) (Q.vertex j)) (b : ¬G.Adj (Q.vertex i) (Q.vertex k)) :
    contacts Q (Q.vertex i)≤3 := by
  classical
  let S := (Finset.univ : Finset (Fin 6)).filter (fun z=>G.Adj (Q.vertex i) (Q.vertex z))
  have sub : S⊆(((Finset.univ : Finset (Fin 6)).erase i).erase j).erase k := by
    intro z mem
    have edge := (Finset.mem_filter.mp mem).2
    exact Finset.mem_erase.mpr ⟨fun eq=>b (eq ▸ edge),
      Finset.mem_erase.mpr ⟨fun eq=>a (eq ▸ edge),
        Finset.mem_erase.mpr ⟨fun eq=>G.irrefl (eq ▸ edge),Finset.mem_univ _⟩⟩⟩
  have cap := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨jk.symm,Finset.mem_erase.mpr ⟨ik.symm,Finset.mem_univ _⟩⟩),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ij.symm,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at cap
  have card : S.card=contacts Q (Q.vertex i) := (Fintype.card_subtype _).symm
  omega


theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+14≤4*δ) (stock : 11≤δ) (long : 12≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (5+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let q := 5
    let T := liftOutside P Q apart
    let Z := Exterior P Q apart
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
    have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
    obtain ⟨h,room,⟨fan⟩⟩ := Odd36FiveDetourRecruit.recruit G minimum margin long stock P Q apart noStandard noDetour
    let A := firstRows T h room
    let b := fan.vertices 0
    let c := fan.vertices 1
    have distinct : b.val≠c.val := fun same=>(by decide : (0 : Fin 2)≠1)
      (fan.distinct (Subtype.ext same))
    have ordered : fan.first.val<fan.last.val := by have gap:=fan.gap;omega
    have bi : outsideEdge P b.val (A fan.first) := (fan.starts 0).symm
    have bj : outsideEdge P b.val (A fan.last) := (fan.ends 0).symm
    have ci : outsideEdge P c.val (A fan.first) := (fan.starts 1).symm
    have cj : outsideEdge P c.val (A fan.last) := (fan.ends 1).symm
    rcases carrier_or_extension symmetric T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj with ready | carrier
    · exact noLift ready
    obtain ⟨s,short,S,w,injective,physical⟩ := carrier
    let B := gapRows T h (by omega) b.val c.val
    have budgetB : fourSum (fun r=>contacts P (B r).val)≤p+6 := by
      have bound := (odd37FiveIncidence% Erdos556External.TwoPathExtension.family_budget)
        (fun _ _ (edge : G.Adj _ _)=>edge.symm) P (forgetOutside P S)
        (fun i j=>(S.vertex j).property i) noStandard (fun r=>(B r).val) w injective
        (fun r=>congrArg Subtype.val (physical r))
      omega
    have sparseB := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift b.val b.property
    have sparseC := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift c.val c.property
    change 2*contacts Q b.val.val≤q+2 at sparseB
    change 2*contacts Q c.val.val≤q+2 at sparseC
    let one : Fin (q+1) := ⟨h+1,by omega⟩
    let two : Fin (q+1) := ⟨h+2,by omega⟩
    have c1 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q one
    have c2 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q two
    have stronger : fourSum (fun r=>contacts Q (B r).val)≤14 := by
      change contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
        contacts Q (Q.vertex two)≤14
      by_contra! excess
      let i : Fin 6 := ⟨h+fan.first.val,by have := fan.first.isLt;omega⟩
      let j : Fin 6 := ⟨h+fan.last.val,by have := fan.last.isLt;omega⟩
      have gap := fan.gap
      have firstRange := fan.first.isLt
      have lastRange := fan.last.isLt
      have smallH : h≤2 := by omega
      have pair : h ≤ i.val ∧ i.val+1 < j.val ∧ j.val≤h+3 := by
        dsimp [i,j]
        omega
      have noNear (w : Exterior P Q apart) (x y : Fin 6)
          (hitX : G.Adj (Q.vertex x) w.val.val) (hitY : G.Adj (Q.vertex y) w.val.val) :
          x.val+1≠y.val := by
        intro step
        exact noLift (CommonNeighborExtension.consecutive symmetric T w.val w.property x y step
          hitX.symm hitY.symm)
      have third (w : Exterior P Q apart) (high : 3≤contacts Q w.val.val)
          (wi : G.Adj (Q.vertex i) w.val.val) (wj : G.Adj (Q.vertex j) w.val.val) :
          ∃ k,Odd36FiveThreeOrder.Third i j k ∧ G.Adj (Q.vertex k) w.val.val := by
        let S := (Finset.univ : Finset (Fin 6)).filter (fun x=>G.Adj w.val.val (Q.vertex x))
        have size : 3≤S.card := by
          rw [show S.card=contacts Q w.val.val from (Fintype.card_subtype _).symm]
          exact high
        let A : Finset (Fin 6) := {i,j}
        have atMost : A.card≤2 := by by_cases same : i=j <;> simp [A,same]
        have out : ∃ k∈S,k∉A := by
          by_contra! sub
          have cap := Finset.card_le_card (show S⊆A from sub)
          omega
        obtain ⟨k,kS,free⟩ := out
        have wk : G.Adj (Q.vertex k) w.val.val := (Finset.mem_filter.mp kS).2.symm
        have ki : k≠i := fun eq=>free (Finset.mem_insert.mpr (.inl eq))
        have kj : k≠j := fun eq=>free (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr eq)))
        exact ⟨k,⟨ki,noNear w k i wk wi,noNear w i k wi wk,kj,noNear w k j wk wj,noNear w j k wj wk⟩,wk⟩
      have allStar (a : Fin 6) (full : 5≤contacts Q (Q.vertex a)) :
          ∀ t,t≠a → G.Adj (Q.vertex a) (Q.vertex t) := by
        intro t ne
        by_contra miss
        have cap := (fivePrior% Erdos556External.Odd39FiveDetour.contact_missing_bound) G Q a t ne.symm miss
        omega
      have lessStar (a : Fin 6) (enough : 4≤contacts Q (Q.vertex a)) :
          ∃ missed : Fin 6,∀ t,t≠a → t≠missed → G.Adj (Q.vertex a) (Q.vertex t) := by
        by_cases universal : ∀ t,t≠a → G.Adj (Q.vertex a) (Q.vertex t)
        · exact ⟨a,fun t ne _=>universal t ne⟩
        push_neg at universal
        obtain ⟨missed,ne,absent⟩ := universal
        refine ⟨missed,fun t ta tm=>?_⟩
        by_contra missing
        have cap := two_missing G Q a missed t ne.symm ta.symm tm.symm absent missing
        omega
      have finish (full less : Fin 6)
          (centers : (full.val=h+1 ∧ less.val=h+2) ∨ (full.val=h+2 ∧ less.val=h+1))
          (f : 5≤contacts Q (Q.vertex full)) (l : 4≤contacts Q (Q.vertex less)) : False := by
        obtain ⟨missed,star⟩ := lessStar less l
        have extend (w : Exterior P Q apart) (high : 3≤contacts Q w.val.val)
            (wi : G.Adj (Q.vertex i) w.val.val) (wj : G.Adj (Q.vertex j) w.val.val) : False := by
          obtain ⟨k,condition,wk⟩ := third w high wi wj
          exact noDetour (Odd36FiveThreeContacts.extend G P Q apart h smallH full less missed centers
            (allStar full f) star w i j k pair condition wi wj wk)
        by_cases bHigh : 3≤contacts Q b.val.val
        · exact extend b bHigh (fan.starts 0) (fan.ends 0)
        exact extend c (by omega) (fan.starts 1) (fan.ends 1)
      by_cases firstFull : 5≤contacts Q (Q.vertex one)
      · exact finish one two (.inl ⟨rfl,rfl⟩) firstFull (by omega)
      exact finish two one (.inr ⟨rfl,rfl⟩) (by omega) (by omega)
    have order := split_order G P Q apart
    let rowB (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
    have lastCount := four_split G minimum P Q apart B
    have finalSurplus : Fintype.card Z<
        Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z} := by
      unfold fourSum at lastCount
      dsimp only at lastCount
      rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
        exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at lastCount
      change _≤_+_+(Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z}) at lastCount
      change Fintype.card V=p+q+2+Fintype.card Z at order
      unfold fourSum at budgetB stronger
      dsimp only at budgetB stronger
      dsimp only [q] at order
      omega
    obtain ⟨a,d,separate,z,first,last⟩ := one_common_neighbour rowB finalSurplus
    exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj a d separate z.val z.property first last)
  · exact Or.inl (Classical.byContradiction noStandard)


#check extend
#print axioms extend
end Erdos556External.Odd36FiveDetour
