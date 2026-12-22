module
import all C13Order46TriangleElevenChordRoutes
import all C13Order46TriangleElevenSmallChord

/-! Christian Hissibini, private. A maximal chord of skip at least
three rules out a four-edge exterior path whose even positions all
have at least four contacts with the triangle and return. -/
namespace Erdos556External.C13Order46TriangleElevenChordIncidence

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13Order43MotifEmbedding (ModeOf embedding line imagesLine)
open C13Order43MotifPaid (support)
open C13Order43MotifModel (V)
open C13Order45MaxChord (Pick skip)
open C13Order46TriangleElevenChordRoutes (seven nine eleven)
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private abbrev V0 := V 0
private def origin : V0 := ⟨0,by decide⟩

private def chord (c : Nat) (x y : V0) : Prop :=
  x≠y ∧ ((x.val=c/8 ∧ y.val=11-c%8) ∨ (y.val=c/8 ∧ x.val=11-c%8))

private instance chordDecision (c : Nat) (x y : V0) : Decidable (chord c x y) := by
  unfold chord
  infer_instance

private def edge (c : Nat) (x y : V0) : Bool :=
  C13Order43MotifModel.edge 0 x y || decide (chord c x y)

private def graph (c : Nat) : RamseyC9.Graph 15 where
  Adj x y := edge c x y=true
  symmetric := by
    intro x y xy
    rcases Bool.or_eq_true_iff.mp xy with main|extra
    · exact Bool.or_eq_true_iff.mpr (.inl ((C13Order43MotifModel.graph 0).symmetric main))
    obtain ⟨ne,forward|back⟩ := (@of_decide_eq_true (chord c x y) (chordDecision c x y) extra : chord c x y)
    · exact Bool.or_eq_true_iff.mpr (.inr (@decide_eq_true (chord c y x) (chordDecision c y x) ⟨ne.symm,.inr forward⟩))
    exact Bool.or_eq_true_iff.mpr (.inr (@decide_eq_true (chord c y x) (chordDecision c y x) ⟨ne.symm,.inl back⟩))
  loopless := by
    intro x yes
    rcases Bool.or_eq_true_iff.mp yes with main|extra
    · exact (C13Order43MotifModel.graph 0).loopless x main
    exact (@of_decide_eq_true (chord c x x) (chordDecision c x x) extra : chord c x x).1 rfl

private theorem realize {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0)
    (P : Pick T) {x y : V0} (near : (graph P.code).Adj x y) :
    (relation G).Adj (embedding v x) (embedding v y) := by
  rcases Bool.or_eq_true_iff.mp near with base|extra
  · exact C13Order43MotifEmbedding.edges v base
  let C := C13Order45MaxChord.actual P
  have length : T.route.length=11 := v.length.symm
  have a : C.a.val=P.code/8 := C13Order45MaxChord.actualLeft P
  have b : C.b.val=11-P.code%8 := (C13Order45MaxChord.actualRight P).trans (by rw [length])
  have image {i : V0} {j : Fin (T.route.length+1)} (same : i.val=j.val) :
      embedding v i=T.route.route.path.vertex j := by
    let t : Fin (C13Order43MotifModel.len 0+1) := (finCongr (congrArg (·+1) v.length)).symm j
    have eq : i=line t := Fin.ext same
    rw [eq]
    exact (imagesLine v t).trans (congrArg _ ((finCongr (congrArg (·+1) v.length)).apply_symm_apply j))
  obtain ⟨_,direct|reversed⟩ := (of_decide_eq_true extra : chord P.code x y)
  · rw [image (direct.1.trans a.symm),image (direct.2.trans b.symm)]
    exact C.edge
  rw [image (reversed.2.trans b.symm),image (reversed.1.trans a.symm)]
  exact (relation G).symmetric C.edge

private def routes (c : Nat) (k : Fin 3) : List (List V0) :=
  let a := if k=0 then seven else if k=1 then nine else eleven
  a[c]?.getD []

private def lengthAt (k : Fin 3) : Nat := 2*k.val+7

private def Valid (c : Nat) (k : Fin 3) (w : List V0) : Prop :=
  w.length=lengthAt k+1 ∧ w.Nodup ∧
    ∀ i : Fin (lengthAt k),edge c (w.getD i.val origin) (w.getD (i.val+1) origin)=true

private instance (c : Nat) (k : Fin 3) (w : List V0) : Decidable (Valid c k w) := by
  unfold Valid
  infer_instance

private theorem verified : ∀ c : Fin 64, ∀ k : Fin 3,
    (routes c.val k).all (fun w=>decide (Valid c.val k w))=true := by
  intro c
  fin_cases c <;> decide +kernel

private def reach (c : Nat) (k : Fin 3) (s : List V0) : List V0 :=
  (routes c k).flatMap (fun w=>
    let a := w.getD 0 origin
    let b := w.getD (lengthAt k) origin
    (if s.contains a then [b] else []) ++ (if s.contains b then [a] else []))

private def hits (c : Nat) (k : Fin 3) (s t : List V0) : Bool :=
  let r := reach c k s
  t.any (fun v=>r.contains v)

private abbrev baseRows := (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.allowed) 0 4

private def rows (c : Nat) : List (List V0) :=
  baseRows.filter (fun s=> !(hits c 2 s s))

private def adjacentRows (c : Nat) (s : List V0) : List (List V0) :=
  let r := reach c 1 s
  (rows c).filter (fun t=> !(t.any (fun v=>r.contains v)))

private theorem covered : ∀ c : Fin 64,3≤skip c.val→skip c.val≤7 →
    (rows c.val).all (fun A=>(adjacentRows c.val A).all (fun B=>
      (adjacentRows c.val B).all (fun C=>hits c.val 0 A C)))=true := by
  intro c
  fin_cases c <;> decide +kernel

private def path {c : Nat} {k : Fin 3} {w : List V0} (proof : Valid c k w) :
    (graph c).SimplePath (lengthAt k) (w.getD 0 origin) (w.getD (lengthAt k) origin) := by
  obtain ⟨count,injective,links⟩ := proof
  refine ⟨fun i=>w.getD i.val origin,?_,rfl,rfl,links⟩
  intro i j eq
  have inside₁ : i.val<w.length := count.symm ▸ i.isLt
  have inside₂ : j.val<w.length := count.symm ▸ j.isLt
  exact Fin.ext ((injective.getD_inj inside₁ inside₂).mp eq)

private theorem witness (c : Fin 64) (k : Fin 3) {A B : List V0} (found : hits c.val k A B=true) :
    ∃ a∈A,∃ b∈B,Nonempty ((graph c.val).SimplePath (lengthAt k) a b) := by
  obtain ⟨b,hb,hit⟩ := List.any_eq_true.mp found
  have listed := List.contains_iff_mem.mp hit
  obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp listed
  have check := of_decide_eq_true (List.all_eq_true.mp (verified c k) w hw)
  have actual := path check
  change b∈(if A.contains (w.getD 0 origin) then [w.getD (lengthAt k) origin] else []) ++
    (if A.contains (w.getD (lengthAt k) origin) then [w.getD 0 origin] else []) at h
  rcases List.mem_append.mp h with pos|neg
  · by_cases ha : A.contains (w.getD 0 origin)
    · simp only [ha,ite_true,List.mem_singleton] at pos
      subst b
      exact ⟨_,List.contains_iff_mem.mp ha,_,hb,⟨actual⟩⟩
    rw [ite_eq_right ha] at pos
    exact (List.not_mem_nil pos).elim
  by_cases ha : A.contains (w.getD (lengthAt k) origin)
  · simp only [ha,ite_true,List.mem_singleton] at neg
    subst b
    exact ⟨_,List.contains_iff_mem.mp ha,_,hb,⟨actual.reverse⟩⟩
  rw [ite_eq_right ha] at neg
  exact (List.not_mem_nil neg).elim

private def pick {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0) (x : Fin n) :=
  (support v x).take 4

private theorem noLink {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0)
    (P : Pick T) (fit : P.code<64) (avoid : ¬G.ContainsCycle 13)
    (k : Fin 3) {q : Nat} (total : lengthAt k+1+q+1=13)
    {x y : Fin n} (outside : On (relation G) q x y (↑(exterior T) : Set (Fin n))) :
    hits P.code k (pick v x) (pick v y)=false := by
  apply Bool.eq_false_of_ne_true
  intro found
  obtain ⟨a,ha,b,hb,⟨inside⟩⟩ := witness ⟨P.code,fit⟩ k found
  have contact {z : Fin n} {i : V0} (member : i∈pick v z) :
      G.adj z (embedding v i)=true := (List.mem_filter.mp ((List.take_sublist 4 (support v z)).subset member)).2
  let core := (priorTuran% C13Order49AnchorWindows Erdos556External.C13Order49AnchorWindows.lift_core)
    G (graph P.code) (embedding v) (fun e=>realize v P e) inside
  have disjoint : Disjoint (Set.range (embedding v)) (↑(exterior T) : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun _ i z=>
      (priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.fresh) v z i)
  let away : On (relation G) q y x (↑(exterior T) : Set (Fin n)) :=
    ⟨outside.path.reverse,fun i=>outside.contained (Fin.rev i)⟩
  exact avoid (total ▸ closes G (connect core away disjoint ((relation G).symmetric (contact hb))) (contact ha))

noncomputable def high {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0) : Finset (Fin n) :=
  (exterior T).filter (fun z=>4≤(support v z).length)

private theorem member {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0)
    (P : Pick T) (fit : P.code<64) (avoid : ¬G.ContainsCycle 13)
    {x : Fin n} (hx : x∈high v) : pick v x∈rows P.code := by
  obtain ⟨inside,grade⟩ := Finset.mem_filter.mp hx
  have sub : (pick v x).Sublist (support v x) := List.take_sublist _ _
  have legal := (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.member) 0
    (sub.trans List.filter_sublist) (show (pick v x).length=4 by simp [pick,grade])
    ((priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.permitted) v inside sub avoid)
  have trivial : On (relation G) 0 x x (↑(exterior T) : Set (Fin n)) :=
    ⟨RamseyC9.Graph.SimplePath.single (relation G) x,fun _=>inside⟩
  exact List.mem_filter.mpr ⟨legal,by simp [noLink v P fit avoid 2 (by decide) trivial]⟩

theorem forbiddenFour {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0)
    (P : Pick T) (large : 3≤skip P.code) (small : skip P.code≤7) (avoid : ¬G.ContainsCycle 13) {x y : Fin n} (hx : x∈high v) (hy : y∈high v)
    (Q : On (relation G) 4 x y (↑(exterior T) : Set (Fin n)))
    (middle : Q.path.vertex (2 : Fin 5)∈high v) : False := by
  classical
  let z := Q.path.vertex (2 : Fin 5)
  have left : On (relation G) 2 x z (↑(exterior T) : Set (Fin n)) := by
    have neq : Q.path.vertex (0 : Fin 5)≠Q.path.vertex (2 : Fin 5) :=
      fun eq=>(by decide : (0 : Fin 5)≠2) (Q.path.injective eq)
    have one := Q.path.consecutive (0 : Fin 4)
    have two := Q.path.consecutive (1 : Fin 4)
    have small := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
      (exterior T) (Q.contained 0) (Q.contained 1) (Q.contained 2) neq one two
    have first : Q.path.vertex (0 : Fin 5)=x := Q.path.first
    simpa only [first,z] using small
  have right : On (relation G) 2 z y (↑(exterior T) : Set (Fin n)) := by
    have neq : Q.path.vertex (2 : Fin 5)≠Q.path.vertex (4 : Fin 5) :=
      fun eq=>(by decide : (2 : Fin 5)≠4) (Q.path.injective eq)
    have third := Q.path.consecutive (2 : Fin 4)
    have fourth := Q.path.consecutive (3 : Fin 4)
    have small := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
      (exterior T) (Q.contained 2) (Q.contained 3) (Q.contained 4) neq third fourth
    have last : Q.path.vertex (4 : Fin 5)=y := Q.path.last
    simpa only [last,z] using small
  have fit : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  have closed := covered ⟨P.code,fit⟩ large small
  have a := member v P fit avoid hx
  have b := member v P fit avoid middle
  have c := member v P fit avoid hy
  have adjacent (w t : List V0) (part : t∈rows P.code) (checked : hits P.code 1 w t=false) :
      t∈adjacentRows P.code w := by
    apply List.mem_filter.mpr
    exact ⟨part,by simpa only [hits,Bool.not_eq_true'] using checked⟩
  have ab := adjacent _ _ b (noLink v P fit avoid 1 (by decide) left)
  have bc := adjacent _ _ c (noLink v P fit avoid 1 (by decide) right)
  have present := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp closed _ a) _ ab) _ bc
  rw [noLink v P fit avoid 0 (by decide) Q] at present
  exact Bool.noConfusion present

theorem cut {n : Nat} {G : Graph n} {T : Triangular G} (view : ModeOf T 0)
    (P : Pick T) (lo : 3≤skip P.code) (hi : skip P.code≤7)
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
    have hW : A⊆exterior T := ha.trans (Finset.filter_subset _ _)
    have inAll (i : Fin 5) : f i∈exterior T := by
      fin_cases i
      · exact hW xH
      · exact hb (sub hu)
      · exact hW yH
      · exact hb (sub hv)
      exact hW zH
    exact forbiddenFour view P lo hi avoid (ha xH) (ha zH) ⟨⟨f,once,rfl,rfl,steps⟩,inAll⟩ (ha yH)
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
end Erdos556External.C13Order46TriangleElevenChordIncidence
