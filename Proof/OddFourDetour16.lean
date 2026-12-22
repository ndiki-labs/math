module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence

/-! Christian Hissibini, private. The equality case of the four-edge
detour at surplus 17, used for the odd ramp starting at m=70. -/
namespace Erdos556External.OddFourDetour16

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u

macro "odd70DetourFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

private theorem permutation (i j : Fin 4) (gap : i.val+1<j.val)
    (penult : Fin 5) (choices : penult=1 ∨ penult=2) :
    ∃ f : Fin 5→Fin 5, Function.Injective f ∧ f 0=0 ∧ f 4=4 ∧
      (f 3=3 ∨ f 3=penult) ∧
      ∃ k : Fin 4,f k.castSucc=i.castAdd 1 ∧ f k.succ=j.castAdd 1 := by
  have options : (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨ (i=1 ∧ j=3) := by omega
  let f (p : List (Fin 5)) (k : Fin 5) := p[k.val]?.getD 0
  rcases options with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨f [0,2,1,3,4],by decide +kernel,rfl,rfl,Or.inl rfl,0,rfl,rfl⟩
  · rcases choices with rfl|rfl
    · exact ⟨f [0,3,2,1,4],by decide +kernel,rfl,rfl,Or.inr rfl,0,rfl,rfl⟩
    exact ⟨f [0,3,1,2,4],by decide +kernel,rfl,rfl,Or.inr rfl,0,rfl,rfl⟩
  exact ⟨f [0,2,1,3,4],by decide +kernel,rfl,rfl,Or.inl rfl,2,rfl,rfl⟩

private theorem universal {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 5) (i : Fin 5)
    (full : 4≤contacts Q (Q.vertex i)) {j : Fin 5} (ne : i≠j) :
    G.Adj (Q.vertex i) (Q.vertex j) := by
  classical
  by_contra missing
  let S := (Finset.univ : Finset (Fin 5)).filter (fun a=>G.Adj (Q.vertex i) (Q.vertex a))
  have cards : S.card=contacts Q (Q.vertex i) := by
    unfold S contacts
    exact (Fintype.card_subtype _).symm
  have above : S⊆((Finset.univ : Finset (Fin 5)).erase i).erase j := by
    intro a inS
    have link := (Finset.mem_filter.mp inS).2
    exact Finset.mem_erase.mpr ⟨fun eq=>missing (eq ▸ link),
      Finset.mem_erase.mpr ⟨fun eq=>G.irrefl (eq ▸ link),Finset.mem_univ _⟩⟩
  have bound := Finset.card_le_card above
  rw [cards,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at bound
  omega

private theorem reorder_extend {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (4+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (clique : ∀ i j : Fin 5, i.val<4 → j.val<4 → i≠j → G.Adj (Q.vertex i) (Q.vertex j))
    (penult : Fin 5) (choices : penult=1 ∨ penult=2)
    (finalEdge : G.Adj (Q.vertex penult) (Q.vertex 4))
    (i j : Fin 4) (gap : i.val+1<j.val) (z : Exterior P Q apart)
    (one : G.Adj (Q.vertex (i.castAdd 1)) z.val.val)
    (two : G.Adj (Q.vertex (j.castAdd 1)) z.val.val) :
    OutsideExtension P Q := by
  obtain ⟨f,once,first,last,lastIndex,k,e₁,e₂⟩ := permutation i j gap penult choices
  have before {l : Fin 5} (low : l.val<4) : (f l).val<4 := by
    by_contra! high
    have bound := (f l).isLt
    have same : f l=f 4 := by rw [last];exact Fin.ext (by omega)
    have impossible := congrArg Fin.val (once same)
    omega
  have step (l : Fin 4) : G.Adj (Q.vertex (f l.castSucc)) (Q.vertex (f l.succ)) := by
    have limit:=l.isLt
    by_cases final : l=3
    · subst l
      change G.Adj (Q.vertex (f 3)) (Q.vertex (f 4))
      rw [last]
      rcases lastIndex with hit|hit
      · rw [hit]
        exact Q.step 3
      rwa [hit]
    apply clique _ _ (before (by exact limit)) (before (by
      change l.val+1<4
      have diff : l.val≠3 := fun eq=>final (Fin.ext eq)
      omega))
    intro same
    have indices := congrArg Fin.val (once same)
    change l.val=l.val+1 at indices
    omega
  let Q' : Path G.Adj (4+1) :=
    ⟨Q.vertex∘f,Q.injective.comp once,step⟩
  have apart' (a : Fin (p+1)) (b : Fin (4+1)) : P.vertex a≠Q'.vertex b := apart a (f b)
  have fresh : ∀ v,(liftOutside P Q' apart').vertex v≠z.val := fun v eq=>
    z.property (f v) (Subtype.ext (congrArg Subtype.val eq))
  have firstLink : outsideEdge P z.val ((liftOutside P Q' apart').vertex k.castSucc) := by
    change G.Adj z.val.val (Q.vertex (f k.castSucc))
    rw [e₁]
    exact one.symm
  have lastLink : outsideEdge P z.val ((liftOutside P Q' apart').vertex k.succ) := by
    change G.Adj z.val.val (Q.vertex (f k.succ))
    rw [e₂]
    exact two.symm
  have grows := CommonNeighborExtension.consecutive (edge:=outsideEdge P)
    (fun _ _ e=>e.symm) (liftOutside P Q' apart') z.val fresh k.castSucc k.succ rfl firstLink lastLink
  obtain ⟨k,lo,hi,R,start,finish,away⟩ :=
    (odd70DetourFact% Erdos556External.TwoPathExtension.from_lifted_extension) P Q' apart' grows
  have eq0 : Q'.vertex 0=Q.vertex 0 := congrArg Q.vertex first
  have eq4 : Q'.vertex (Fin.last 4)=Q.vertex (Fin.last 4) := congrArg Q.vertex last
  exact ⟨k,lo,hi,R,start.trans eq0,finish.trans eq4,away⟩

theorem recruit_two {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+16≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (4+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    Nonempty (FourRowNonconsecutive.Witnesses
      (fun (i : Fin 4) (z : Exterior P Q apart)=>G.Adj (Q.vertex (i.castAdd 1)) z.val.val) 2) := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let A := firstRows T 0 (by decide : 0+3≤4)
  let row (r : Fin 4) (z : Z) := G.Adj (Q.vertex (r.castAdd 1)) z.val.val
  let count (r : Fin 4) := contacts Q (Q.vertex (r.castAdd 1))
  let E := T.window (D:=3) ⟨0,by decide⟩
  have pBound : fourSum (fun r=>contacts P (A r).val)≤p+4 := by
    exact (odd70DetourFact% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ e=>e.symm) P (forgetOutside P E) (fun i j=>(E.vertex j).property i) standard
      (fun r=>(A r).val) id (fun _ _ eq=>eq) (fun _=>rfl)
  have each (i : Fin 4) : count i≤4 :=
    contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q (i.castAdd 1)
  have qBound : count 0+count 1+count 2+count 3≤16 := by
    have e₀ := each 0
    have e₁ := each 1
    have e₂ := each 2
    have e₃ := each 3
    omega
  have total := four_split G minimum P Q apart A
  unfold fourSum at total pBound
  dsimp only at total pBound
  rw [exterior_rows G P Q apart A 0,exterior_rows G P Q apart A 1,
    exterior_rows G P Q apart A 2,exterior_rows G P Q apart A 3] at total
  let neighbors := Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
    Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}
  change 4*δ≤_+(count 0+count 1+count 2+count 3)+neighbors at total
  have n := split_order G P Q apart
  change Fintype.card V=p+4+2+Fintype.card Z at n
  have disjoint (i j : Fin 4) (step : i.val+1=j.val) (z : Z) : ¬(row i z ∧ row j z) :=
    by
      have cast (r : Fin 4) : (⟨0+r.val,by have := r.isLt;omega⟩ : Fin 5)=r.castAdd 1 :=
        Fin.ext (Nat.zero_add _)
      simpa only [row,cast] using consecutive_disjoint G P Q apart detour 0 (by decide) i j step z
  by_cases plenty : Fintype.card Z+3<neighbors
  · exact FourRowNonconsecutive.recruit row 2 (by decide) disjoint plenty
  have fullEither (i j : Fin 4) (different : i≠j) :
      4≤count i ∨ 4≤count j := by
    have e₀:=each 0
    have e₁:=each 1
    have e₂:=each 2
    have e₃:=each 3
    have ip : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    have jp : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases ip with rfl|rfl|rfl|rfl <;> rcases jp with rfl|rfl|rfl|rfl <;>
      first | contradiction | omega
  have clique (i j : Fin 5) (a : i.val<4) (b : j.val<4) (ne : i≠j) :
      G.Adj (Q.vertex i) (Q.vertex j) := by
    have diff : (⟨i.val,a⟩ : Fin 4)≠⟨j.val,b⟩ := fun same=>ne (Fin.ext (congrArg (fun w : Fin 4=>w.val) same))
    rcases fullEither _ _ diff with first| second
    · exact universal G Q i first ne
    exact (universal G Q j second ne.symm).symm
  have finish : G.Adj (Q.vertex 1) (Q.vertex 4) ∨ G.Adj (Q.vertex 2) (Q.vertex 4) := by
    rcases fullEither 1 2 (by decide) with first|second
    · exact Or.inl (universal G Q 1 first (by decide))
    exact Or.inr (universal G Q 2 second (by decide))
  obtain ⟨fan⟩ := FourRowNonconsecutive.recruit row 1 (by decide) disjoint
    (show Fintype.card Z+3*(1-1)<neighbors by omega)
  rcases finish with edge|edge
  · exact (detour (reorder_extend G P Q apart clique 1 (Or.inl rfl) edge fan.first fan.last fan.gap
      (fan.vertices 0) (fan.starts 0) (fan.ends 0))).elim
  exact (detour (reorder_extend G P Q apart clique 2 (Or.inr rfl) edge fan.first fan.last fan.gap
    (fan.vertices 0) (fan.starts 0) (fan.ends 0))).elim

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+16≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (4+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let q := 4
    let h := 0
    have room : h+3≤q := by decide
    let T := liftOutside P Q apart
    let Z := Exterior P Q apart
    let A := firstRows T h room
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
    have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
    obtain ⟨fan⟩ := recruit_two G minimum margin P Q apart noStandard noDetour
    let b := fan.vertices 0
    let c := fan.vertices 1
    have distinct : b.val≠c.val := fun same=>(by decide : (0 : Fin 2)≠1)
      (fan.distinct (Subtype.ext same))
    have ordered : fan.first.val<fan.last.val := by have gap:=fan.gap;omega
    have physicalA (r : Fin 4) : (A r).val=Q.vertex (r.castAdd 1) := by
      change Q.vertex ⟨h+r.val,by have := r.isLt;omega⟩=Q.vertex (r.castAdd 1)
      exact congrArg Q.vertex (Fin.ext (Nat.zero_add _))
    have bi : outsideEdge P b.val (A fan.first) := by
      change G.Adj b.val.val (A fan.first).val
      rw [physicalA]
      exact (fan.starts 0).symm
    have bj : outsideEdge P b.val (A fan.last) := by
      change G.Adj b.val.val (A fan.last).val
      rw [physicalA]
      exact (fan.ends 0).symm
    have ci : outsideEdge P c.val (A fan.first) := by
      change G.Adj c.val.val (A fan.first).val
      rw [physicalA]
      exact (fan.starts 1).symm
    have cj : outsideEdge P c.val (A fan.last) := by
      change G.Adj c.val.val (A fan.last).val
      rw [physicalA]
      exact (fan.ends 1).symm
    rcases carrier_or_extension symmetric T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj with ready | carrier
    · exact noLift ready
    obtain ⟨s,short,S,w,injective,physical⟩ := carrier
    let B := gapRows T h (by omega) b.val c.val
    have budgetB : fourSum (fun r=>contacts P (B r).val)≤p+6 := by
      have bound := (odd70DetourFact% Erdos556External.TwoPathExtension.family_budget)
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
    have qBoundB : fourSum (fun r=>contacts Q (B r).val)≤3*q+2 := by
      change contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
        contacts Q (Q.vertex two)≤3*q+2
      omega
    have order := split_order G P Q apart
    let rowB (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
    have lastCount := four_split G minimum P Q apart B
    dsimp only [q,h] at budgetB qBoundB order lastCount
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
      unfold fourSum at budgetB qBoundB
      dsimp only at budgetB qBoundB
      dsimp only [q] at order
      omega
    obtain ⟨a,d,separate,z,first,last⟩ := one_common_neighbour rowB finalSurplus
    exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj a d separate z.val z.property first last)
  · exact Or.inl (Classical.byContradiction noStandard)


#check extend
#print axioms extend
end Erdos556External.OddFourDetour16
