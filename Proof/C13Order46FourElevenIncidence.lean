module
import all C13Order45FourElevenMotif
import all C13ExteriorFourPathBound
import all C13Order45TuranReturn

/-! Christian Hissibini, private. Four-contact light rows cannot
occupy the even positions of a four-edge exterior path. -/
namespace Erdos556External.C13Order46FourElevenIncidence

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior light)
open C13Order43MotifEmbedding (ModeOf embedding)
open C13Order43MotifPaid (support)
open C13Order49AnchorWindows (contacts)
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private abbrev V := C13Order43MotifModel.V 2
private abbrev allowed := C13Order45MotifLight.candidates 2 4

private def routesNine : Array (List Nat) :=
#[
  [],[],[],[],[],[],[0, 12, 14, 13, 11, 10, 9, 8, 7, 6],[],[],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[1, 0, 12, 14, 13, 11, 10, 9, 8, 7],[1, 0, 12, 14, 15, 13, 11, 10, 9, 8],[],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[],[],[],[],[],
  [],[],[],[],[],[],[],[2, 1, 0, 12, 13, 11, 10, 9, 8, 7],[2, 1, 0, 12, 14, 13, 11, 10, 9, 8],[2, 1, 0, 12, 14, 15, 13, 11, 10, 9],[],[2, 3, 4, 5, 6, 7, 8, 9, 10, 11],[],[],[],[],
  [],[],[],[],[],[],[],[],[3, 2, 1, 0, 12, 13, 11, 10, 9, 8],[3, 2, 1, 0, 12, 14, 13, 11, 10, 9],[3, 2, 1, 0, 12, 14, 15, 13, 11, 10],[],[],[3, 4, 5, 6, 7, 8, 9, 10, 11, 13],[],[],
  [],[],[],[],[],[],[],[],[],[4, 3, 2, 1, 0, 12, 13, 11, 10, 9],[4, 3, 2, 1, 0, 12, 14, 13, 11, 10],[],[4, 5, 6, 7, 8, 9, 10, 11, 13, 12],[],[],[],
  [5, 6, 7, 8, 9, 10, 11, 13, 12, 0],[],[],[],[],[],[],[],[],[],[],[5, 4, 3, 2, 1, 0, 12, 14, 13, 11],[5, 6, 7, 8, 9, 10, 11, 13, 14, 12],[5, 4, 3, 2, 1, 0, 12, 14, 15, 13],[],[],
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],
  [],[7, 8, 9, 10, 11, 13, 14, 12, 0, 1],[7, 8, 9, 10, 11, 13, 12, 0, 1, 2],[],[],[],[],[],[],[],[],[],[],[7, 6, 5, 4, 3, 2, 1, 0, 12, 13],[],[],
  [],[8, 9, 10, 11, 13, 14, 15, 12, 0, 1],[8, 9, 10, 11, 13, 14, 12, 0, 1, 2],[8, 9, 10, 11, 13, 12, 0, 1, 2, 3],[],[],[],[],[],[],[],[],[8, 7, 6, 5, 4, 3, 2, 1, 0, 12],[],[],[],
  [9, 8, 7, 6, 5, 4, 3, 2, 1, 0],[],[9, 10, 11, 13, 14, 15, 12, 0, 1, 2],[9, 10, 11, 13, 14, 12, 0, 1, 2, 3],[9, 10, 11, 13, 12, 0, 1, 2, 3, 4],[],[],[],[],[],[],[],[],[],[],[],
  [],[10, 9, 8, 7, 6, 5, 4, 3, 2, 1],[],[10, 11, 13, 14, 15, 12, 0, 1, 2, 3],[10, 11, 13, 14, 12, 0, 1, 2, 3, 4],[],[],[],[],[],[],[],[],[],[],[],
  [],[],[11, 10, 9, 8, 7, 6, 5, 4, 3, 2],[],[],[],[11, 13, 12, 0, 1, 2, 3, 4, 5, 6],[],[],[],[],[],[],[],[],[],
  [],[],[],[],[12, 13, 11, 10, 9, 8, 7, 6, 5, 4],[],[],[],[12, 0, 1, 2, 3, 4, 5, 6, 7, 8],[],[],[],[],[],[],[],
  [],[],[],[13, 11, 10, 9, 8, 7, 6, 5, 4, 3],[],[],[],[13, 12, 0, 1, 2, 3, 4, 5, 6, 7],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]
]

private def routesSeven : Array (List Nat) :=
#[
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[1, 0, 12, 14, 13, 11, 10, 9],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[2, 1, 0, 12, 14, 13, 11, 10],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],
  [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]
]

private def route (k : Fin 2) (a b : V) : List V :=
  let table := if k=0 then routesSeven else routesNine
  (table[a.val*16+b.val]?.getD []).map (fun i=>⟨i%16,Nat.mod_lt _ (by decide)⟩)

private def go (k : Fin 2) (a b : V) : Bool := !(route k a b).isEmpty

private def Valid (k : Fin 2) (a b : V) : Prop :=
  let w := route k a b
  w.length=2*k.val+8 ∧ w.Nodup ∧ w.getD 0 a=a ∧ w.getD (2*k.val+7) a=b ∧
    ∀ i : Fin (2*k.val+7), C13Order43MotifModel.edge 2 (w.getD i.val a) (w.getD (i.val+1) a)=true

private instance (k : Fin 2) (a b : V) : Decidable (Valid k a b) := by
  unfold Valid
  infer_instance

private theorem checkedPaths : ∀ k : Fin 2,∀ a b : V,go k a b=true→Valid k a b := by decide +kernel

private def hit (k : Fin 2) (A B : List V) : Bool := A.any (fun a=>B.any (go k a))

private def realPath (k : Fin 2) (a b : V) (yes : go k a b=true) :
    (C13Order43MotifModel.graph 2).SimplePath (2*k.val+7) a b := by
  obtain ⟨len,once,first,last,edges⟩ := checkedPaths k a b yes
  let w := route k a b
  refine ⟨fun i=>w.getD i.val a,?_,first,last,edges⟩
  intro i j eq
  have hi : i.val<w.length := by rw [show w.length=2*k.val+8 from len];exact i.isLt
  have hj : j.val<w.length := by rw [show w.length=2*k.val+8 from len];exact j.isLt
  exact Fin.ext ((once.getD_inj hi hj).mp eq)

private def exceptionalOne : List V := ([0,2,10,13] : List Nat).map (fun i=>⟨i%16,Nat.mod_lt _ (by decide)⟩)
private def exceptionalTwo : List V := ([1,9,11,12] : List Nat).map (fun i=>⟨i%16,Nat.mod_lt _ (by decide)⟩)

private theorem checkedPairs : allowed.all (fun A=>allowed.all (fun B=>
    hit 1 A B || decide ((A=exceptionalOne ∧ B=exceptionalOne) ∨
      (A=exceptionalTwo ∧ B=exceptionalTwo))))=true := by decide +kernel

private theorem checkedFour : hit 0 exceptionalOne exceptionalOne=true ∧
    hit 0 exceptionalTwo exceptionalTwo=true := by decide +kernel

private def pick {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 2) (x : Fin n) :=
  (support v x).take 4

private theorem valid {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 2)
    {x : Fin n} (hx : x∈light T) (fee : 4≤(support v x).length) (avoid : ¬G.ContainsCycle 13) :
    pick v x ∈ allowed := by
  have sub : (pick v x).Sublist (support v x) := List.take_sublist _ _
  have real := C13Order45MotifLight.realizedRow v hx sub avoid
  rw [show (pick v x).length=4 by simp [pick,fee]] at real
  exact real

private theorem noLink {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 2)
    (avoid : ¬G.ContainsCycle 13) {q : Nat} (k : Fin 2) (size : (2*k.val+7)+q+2=13)
    {x y : Fin n} (P : On (relation G) q x y (↑(exterior T) : Set (Fin n))) :
    hit k (pick v x) (pick v y)=false := by
  apply Bool.eq_false_of_ne_true
  intro found
  obtain ⟨a,ha,h⟩ := List.any_eq_true.mp found
  obtain ⟨b,hb,link⟩ := List.any_eq_true.mp h
  have contact {z : Fin n} {i : V} (seen : i∈pick v z) :
      G.adj z (embedding v i)=true := (List.mem_filter.mp ((List.take_sublist 4 (support v z)).subset seen)).2
  let core := (priorTuran% C13Order49AnchorWindows Erdos556External.C13Order49AnchorWindows.lift_core)
    G (C13Order43MotifModel.graph 2) (embedding v) (fun e=>C13Order43MotifEmbedding.edges v e)
    (realPath k a b link)
  have apart : Disjoint (Set.range (embedding v)) (↑(exterior T) : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun _ i z=>
      (priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.fresh) v z i)
  let away : On (relation G) q y x (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path.reverse,fun j=>P.contained (Fin.rev j)⟩
  have exactLength : (2*k.val+7)+1+q+1=13 := by omega
  exact avoid (exactLength ▸ closes G (connect core away apart ((relation G).symmetric (contact hb))) (contact ha))

private theorem typePair {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 2)
    (avoid : ¬G.ContainsCycle 13) {x y : Fin n} (hx : x∈light T) (hy : y∈light T)
    (fx : 4≤(support v x).length) (fy : 4≤(support v y).length)
    (P : On (relation G) 2 x y (↑(exterior T) : Set (Fin n))) :
    (pick v x=exceptionalOne ∧ pick v y=exceptionalOne) ∨
      (pick v x=exceptionalTwo ∧ pick v y=exceptionalTwo) := by
  have a := valid v hx fx avoid
  have b := valid v hy fy avoid
  have equation := List.all_eq_true.mp (List.all_eq_true.mp checkedPairs _ a) _ b
  rw [noLink v avoid 1 (by decide) P,Bool.false_or] at equation
  exact of_decide_eq_true equation

noncomputable def high {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 2) : Finset (Fin n) :=
  (light T).filter (fun z=>4≤(support v z).length)

theorem forbiddenFour {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 2)
    (avoid : ¬G.ContainsCycle 13) {x y : Fin n} (hx : x∈high v) (hy : y∈high v)
    (P : On (relation G) 4 x y (↑(exterior T) : Set (Fin n)))
    (middle : P.path.vertex (2 : Fin 5)∈high v) : False := by
  classical
  let z := P.path.vertex (2 : Fin 5)
  obtain ⟨xL,fx⟩ := Finset.mem_filter.mp hx
  obtain ⟨yL,fy⟩ := Finset.mem_filter.mp hy
  obtain ⟨zL,fz⟩ := Finset.mem_filter.mp middle
  have left : On (relation G) 2 x z (↑(exterior T) : Set (Fin n)) := by
    have neq : P.path.vertex (0 : Fin 5)≠P.path.vertex (2 : Fin 5) :=
      fun eq=>(by decide : (0 : Fin 5)≠2) (P.path.injective eq)
    have one := P.path.consecutive (0 : Fin 4)
    have two := P.path.consecutive (1 : Fin 4)
    have small := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
      (exterior T) (P.contained 0) (P.contained 1) (P.contained 2) neq one two
    have first : P.path.vertex (0 : Fin 5)=x := P.path.first
    simpa only [first,z] using small
  have right : On (relation G) 2 z y (↑(exterior T) : Set (Fin n)) := by
    have neq : P.path.vertex (2 : Fin 5)≠P.path.vertex (4 : Fin 5) :=
      fun eq=>(by decide : (2 : Fin 5)≠4) (P.path.injective eq)
    have third := P.path.consecutive (2 : Fin 4)
    have fourth := P.path.consecutive (3 : Fin 4)
    have small := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
      (exterior T) (P.contained 2) (P.contained 3) (P.contained 4) neq third fourth
    have last : P.path.vertex (4 : Fin 5)=y := P.path.last
    simpa only [last,z] using small
  have pair₁ := typePair v avoid xL zL fx fz left
  have pair₂ := typePair v avoid zL yL fz fy right
  have empty := noLink v avoid 0 (by decide) P
  have distinct : exceptionalOne≠exceptionalTwo := by decide +kernel
  rcases pair₁ with ⟨a,b⟩|⟨a,b⟩ <;> rcases pair₂ with ⟨c,d⟩|⟨c,d⟩
  · rw [a,d,checkedFour.1] at empty
    exact Bool.noConfusion empty
  · exact distinct (b.symm.trans c)
  · exact distinct (c.symm.trans b)
  rw [a,d,checkedFour.2] at empty
  exact Bool.noConfusion empty

theorem cut {n : Nat} {G : Graph n} {T : Triangular G} (view : ModeOf T 2)
    (avoid : ¬G.ContainsCycle 13) (A B : Finset (Fin n)) (apart : Disjoint A B)
    (ha : A⊆high view) (hb : B⊆exterior T) : directed G A B≤A.card+2*B.card := by
  classical
  let large := B.filter (fun z=>3≤(row G A z).card)
  let small := B\large
  have sub : large⊆B := Finset.filter_subset _ _
  have all : large∪small=B := Finset.union_sdiff_of_subset sub
  have disjoint : Disjoint large small :=
    Finset.disjoint_left.mpr (fun _ h hS=>(Finset.mem_sdiff.mp hS).2 h)
  have distinctRows (u : Fin n) (hu : u∈large) (v : Fin n) (hv : v∈large) (uv : u≠v) :
      Disjoint (row G A u) (row G A v) := by
    apply Finset.disjoint_left.mpr
    intro y yu yv
    have uCard : 3≤(row G A u).card := (Finset.mem_filter.mp hu).2
    have vCard : 3≤(row G A v).card := (Finset.mem_filter.mp hv).2
    have uBig : 0<((row G A u).erase y).card := by rw [Finset.card_erase_of_mem yu];omega
    obtain ⟨x,xHere⟩ := Finset.card_pos.mp uBig
    obtain ⟨xy,xu⟩ := Finset.mem_erase.mp xHere
    have vBig : 0<(((row G A v).erase y).erase x).card := by
      by_cases hx : x∈(row G A v).erase y
      · rw [Finset.card_erase_of_mem hx,Finset.card_erase_of_mem yv];omega
      rw [Finset.erase_eq_of_notMem hx,Finset.card_erase_of_mem yv]
      omega
    obtain ⟨z,zHere⟩ := Finset.card_pos.mp vBig
    obtain ⟨zx,zy,zv⟩ := (Finset.mem_erase.mp zHere).imp_right Finset.mem_erase.mp
    obtain ⟨xH,ux⟩ := Finset.mem_filter.mp xu
    obtain ⟨yH,uy⟩ := Finset.mem_filter.mp yu
    obtain ⟨_,vy⟩ := Finset.mem_filter.mp yv
    obtain ⟨zH,vz⟩ := Finset.mem_filter.mp zv
    have different {a b : Fin n} (ha : a∈A) (hb : b∈B) : a≠b :=
      fun eq=>Finset.disjoint_left.mp apart ha (eq ▸ hb)
    have xuNe := different xH (sub hu)
    have xvNe := different xH (sub hv)
    have yuNe := different yH (sub hu)
    have yvNe := different yH (sub hv)
    have zuNe := different zH (sub hu)
    have zvNe := different zH (sub hv)
    let f : Fin 5→Fin n := ![x,u,y,v,z]
    have once : Function.Injective f := by
      intro i j eq
      fin_cases i <;> fin_cases j <;>
        simp_all [f,Ne.symm xy,Ne.symm zx,Ne.symm zy,Ne.symm uv,Ne.symm xuNe,
          Ne.symm xvNe,Ne.symm yuNe,Ne.symm yvNe,Ne.symm zuNe,Ne.symm zvNe]
    have steps (i : Fin 4) : (relation G).Adj (f i.castSucc) (f i.succ) := by
      have xu' : (relation G).Adj x u := (relation G).symmetric ux
      have yv' : (relation G).Adj y v := (relation G).symmetric vy
      fin_cases i
      · exact xu'
      · exact uy
      · exact yv'
      exact vz
    have hW : A⊆exterior T := ha.trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
    have inAll (i : Fin 5) : f i∈exterior T := by
      fin_cases i
      · exact hW xH
      · exact hb (sub hu)
      · exact hW yH
      · exact hb (sub hv)
      exact hW zH
    exact forbiddenFour view avoid (ha xH) (ha zH) ⟨⟨f,once,rfl,rfl,steps⟩,inAll⟩ (ha yH)
  have contained : large.biUnion (row G A)⊆A := by
    intro y hy
    obtain ⟨z,_,spot⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_filter.mp spot).1
  have largeFee := Finset.card_le_card contained
  rw [Finset.card_biUnion distinctRows] at largeFee
  have smallRow (z : Fin n) (hz : z∈small) : (row G A z).card≤2 := by
    obtain ⟨inL,notLarge⟩ := Finset.mem_sdiff.mp hz
    by_contra! sized
    exact notLarge (Finset.mem_filter.mpr ⟨inL,sized⟩)
  have smallFee := Finset.sum_le_sum smallRow
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at smallFee
  have smallCap := Finset.card_le_card (Finset.sdiff_subset : small⊆B)
  change small.card≤B.card at smallCap
  calc
    directed G A B = (∑ z∈large,(row G A z).card)+(∑ z∈small,(row G A z).card) := by
      rw [symmetric G A B,directed_rows,←all,Finset.sum_union disjoint]
    _ ≤ A.card+2*B.card := by omega


#print axioms cut
end Erdos556External.C13Order46FourElevenIncidence
