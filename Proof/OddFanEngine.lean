module
import all OddFanEmbed
import all Erdos556External.BicycleLengthBound
import all ShortBicycleGrowth
import all SmallThreeBalls
import all Erdos556.RamseyBridge

namespace Erdos556External.OddFanClose
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice ActualOddBase
open OddFanThetaProof OddFanThetaTrace OddFanMin
set_option autoImplicit false
set_option maxHeartbeats 2300000

def SoundGap (Gap : Nat → Nat → Nat → Prop) :=
  ∀ p i j, i≤p → j≤p → Gap p i j → i<j ∧ Gap p (p-j) (p-i)

def Catalogue (Gap : Nat → Nat → Nat → Prop) (rim credit floor : Nat) :=
  ∀ {p q i g : Nat}, p≤rim-2 → Gap p i (i+g) → 4≤q → q≤11 → 2*i+g≤p →
    ¬(g<q+2 ∧ p+q+2≤rim+g) → Paid p q i g rim credit floor

variable {Gap : Nat → Nat → Nat → Prop} {rim credit floor : Nat}
variable {V : Type} {G : SimpleGraph V} {p q : Nat}

def flip {n : Nat} (i : Fin (n+1)) : Fin (n+1):= ⟨n-i.val,by omega⟩

def back (P : Path G.Adj (p+1)) : Path G.Adj (p+1):=reversed (fun _ _ h=>h.symm) P

theorem head (P : Path G.Adj (p+1)) : (back P).vertex 0=P.vertex (Fin.last p) := by
  simp [back,reversed,Fin.last]

theorem tail (P : Path G.Adj (p+1)) : (back P).vertex (Fin.last p)=P.vertex 0 := by
  simp [back,reversed,Fin.last]

theorem twice (P : Path G.Adj (p+1)) (a : Fin (p+1)) : (back P).vertex (flip a)=P.vertex a := by
  apply congrArg P.vertex
  apply Fin.ext
  change p-(p-a.val)=a.val
  omega

theorem noBack (P : Path G.Adj (p+1)) (noGrowth : ¬ExtendsBy P (rim-p)) :
    ¬ExtendsBy (back P) (rim-p) := by
  rintro ⟨d,lo,hi,R,h,t⟩
  exact noGrowth ⟨d,lo,hi,back R,(head R).trans (t.trans (tail P)),(tail R).trans (h.trans (head P))⟩

theorem minimal (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (short : Shortest P Q) :
    Shortest (back P) (back Q) := by
  intro d lo hi R h t apart
  apply short d lo hi (back R) ((head R).trans (t.trans (tail Q))) ((tail R).trans (h.trans (head Q)))
  intro a b e
  apply apart (flip a) (flip b)
  exact (twice P a).trans e

variable [Fintype V] {δ : Nat}

theorem left (valid : SoundGap Gap) (paid : Catalogue Gap rim credit floor) (top : rim≤30)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (margin : Fintype.card V+credit≤4*δ) (stock : floor≤δ) (roof : p≤rim-2)
    (absent : ¬(labelled G).HasCycleLength (rim+1))
    {D : Set V} {z : V} (single : D={z})
    (P : Path (G.induce Dᶜ).Adj (p+1)) (Q : Path (G.induce Dᶜ).Adj (q+1))
    (link : G.Adj (P.vertex 0).val (P.vertex (Fin.last p)).val)
    (base : G.Adj (P.vertex 0).val z) (tip : G.Adj (P.vertex (Fin.last p)).val z)
    (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noGrowth : ¬ExtendsBy P (rim-p)) (short : Shortest P Q)
    (i j : Fin (p+1)) (enter : G.Adj (P.vertex i).val (Q.vertex 0).val)
    (leave : G.Adj (Q.vertex (Fin.last q)).val (P.vertex j).val)
    (lo : 4≤q) (hi : q≤11) (gap : Gap p i.val j.val)
    (idx : i.val+j.val≤p) : False := by
  have order := (valid p i.val j.val (by omega) (by omega) gap).1
  let g:=j.val-i.val
  have relation : i.val+g=j.val := by dsimp [g];omega
  have shape : Gap p i.val (i.val+g) := by rw [relation];exact gap
  by_cases easy : g<q+2 ∧ p+q+2≤rim+g
  · exact noGrowth (C16Splice.insert (G.induce Dᶜ) P Q apart i j
      (by omega) (by omega) (by omega) enter leave)
  exact OddFanEmbed.impossible minimum margin stock absent single P Q link base tip apart noGrowth short i j
    enter leave (by omega) relation (by
      intro W inst d H v board
      exact paid roof shape lo hi (by omega) easy board)

theorem close (valid : SoundGap Gap) (paid : Catalogue Gap rim credit floor) (top : rim≤30)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (margin : Fintype.card V+credit≤4*δ) (stock : floor≤δ) (roof : p≤rim-2)
    (absent : ¬(labelled G).HasCycleLength (rim+1))
    {D : Set V} {z : V} (single : D={z})
    (P : Path (G.induce Dᶜ).Adj (p+1)) (Q : Path (G.induce Dᶜ).Adj (q+1))
    (link : G.Adj (P.vertex 0).val (P.vertex (Fin.last p)).val)
    (base : G.Adj (P.vertex 0).val z) (tip : G.Adj (P.vertex (Fin.last p)).val z)
    (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noGrowth : ¬ExtendsBy P (rim-p)) (short : Shortest P Q)
    (i j : Fin (p+1)) (enter : G.Adj (P.vertex i).val (Q.vertex 0).val)
    (leave : G.Adj (Q.vertex (Fin.last q)).val (P.vertex j).val)
    (lo : 4≤q) (hi : q≤11) (gap : Gap p i.val j.val) : False := by
  by_cases idx : i.val+j.val≤p
  · exact left valid paid top minimum margin stock roof absent single P Q link base tip apart noGrowth short i j enter leave lo hi gap idx
  refine left valid paid top minimum margin stock roof absent single (back P) (back Q) ?_ ?_ ?_
    (fun a b=>apart (flip a) (flip b)) (noBack P noGrowth) (minimal P Q short)
    (flip j) (flip i) ?_ ?_ lo hi ?_ ?_
  · rw [head,tail];exact link.symm
  · rw [head];exact tip
  · rw [tail];exact base
  · rw [twice,head];exact leave.symm
  · rw [twice,tail];exact enter.symm
  · exact (valid _ _ _ (by omega) (by omega) gap).2
  dsimp [flip];omega

#print axioms close
end Erdos556External.OddFanClose

namespace Erdos556External.OddFanEngine
open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 3000000


open OddFanClose

def Routes (Gap : Nat → Nat → Nat → Prop) (rim floor links : Nat) :=
  ∀ {U : Type} [Fintype U] {p d : Nat} (G : SimpleGraph U) (P : Path G.Adj (p+1)),
    (∀ v,d≤degree G.Adj v) → ¬Extends P →
    (∀ D : Set U,D.ncard<links → (G.induce Dᶜ).Connected) →
    floor-1≤d → 3≤p → p≤rim-2 →
    (∃ i j : Fin (p+1),Gap p i.val j.val ∧
      ∃ q : Nat,4≤q ∧ ∃ Q : Path G.Adj (q+1),(∀ a b,P.vertex a≠Q.vertex b) ∧
      G.Adj (P.vertex i) (Q.vertex 0) ∧ G.Adj (Q.vertex (Fin.last q)) (P.vertex j)) ∨
    (∀ v : Outside P,Nat.card {z : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v z}≤2)

theorem triangle {V : Type} [Fintype V] {δ rim floor credit links k : Nat}
    {Gap : Nat → Nat → Nat → Prop}
    (sound : SoundGap Gap) (routes : Routes Gap rim floor links) (cat : Catalogue Gap rim credit floor)
    (lengthLo : 16≤rim) (lengthHi : rim≤30)
    (enough : rim+5≤2*floor) (slack : 2≤credit) (cross : links≤k+2)
    (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (lower : rim+1≤Fintype.card V)
    (density : Fintype.card V+credit≤4*δ) (degreeFloor : floor≤δ)
    (volume : Fintype.card V-3<3*(δ-3+1+k)+k)
    (connected : ∀ S : Set V,S.ncard<k+3 → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (close : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    (labelled G).HasCycleLength (rim+1) := by
  classical
  obtain ⟨T,initialOrder,short,initial⟩ := SmallThreeBalls.seed (k:=k) G minimum
    (by omega) (fun S few=>connected S (by omega)) (by omega) triangle close
  let admits := fun p : Nat=>Nonempty (Bicycle T p)
  let p := Nat.findGreatest admits (rim-2)
  have pCap : p≤rim-2 := Nat.findGreatest_le _
  have existsB : Nonempty (Bicycle T p) :=
    Nat.findGreatest_spec (P:=admits) (m:=initialOrder) (n:=rim-2) (by omega) initial
  obtain ⟨B⟩ := existsB
  have optimal (q : Nat) (room : q≤rim-2) (witness : Nonempty (Bicycle T q)) : q≤p :=
    Nat.le_findGreatest room witness
  by_contra cycleFree
  let D := T.deleted
  have deleted : D={T.path.vertex ⟨2,by decide⟩} := by
    ext v
    constructor
    · rintro ⟨j,hj,rfl⟩
      have index : j=(⟨2,by decide⟩ : Fin 3) := Fin.ext (by
        change j.val=2
        change j.val≠0 ∧ j.val≠1 at hj
        have h := j.isLt
        omega)
      simp only [index,Set.mem_singleton_iff]
    · intro member
      have same : v=T.path.vertex ⟨2,by decide⟩ := Set.mem_singleton_iff.mp member
      exact ⟨⟨2,by decide⟩,by decide,same.symm⟩
  have removed : D.ncard=1 := by rw [deleted];simp
  let G0 := G.induce Dᶜ
  let P : Path G0.Adj (p+1) := B.standardDeleted
  have minimum0 (v : ↥(Dᶜ)) : δ-1≤degree G0.Adj v := by
    have old := minimum v.val
    have loss : degree G.Adj v.val≤degree G0.Adj v+1 := by
      simpa only [removed] using degree_after_deletion G D v
    omega
  have order0 : Fintype.card ↥(Dᶜ)+1=Fintype.card V := by
    simpa only [removed] using complement_order D

  have margin : Fintype.card ↥(Dᶜ)≤4*(δ-1)+1 := by omega
  have network : ∀ S : Set ↥(Dᶜ),S.ncard<links → (G0.induce Sᶜ).Connected :=
    CoupledPathComponents.connected_after_deletion G (k:=links) (allowance:=1)
      (fun U few=>connected U (by omega)) D (by omega)
  have noGrowth : ¬ShortExteriorSplice.ExtendsBy P (rim-p) := by
    intro growth
    obtain ⟨d,positive,small,witness⟩ := ShortBicycleGrowth.fixed_base T B growth
    by_cases room : p+d≤rim-2
    · have bound := optimal (p+d) room witness
      omega
    obtain ⟨grown⟩ := witness
    have pair := BicycleCyclePair.cycles T grown
    rcases (show p+d=rim-1 ∨ p+d=rim by omega) with first|last
    · exact cycleFree (by simpa only [show p+d+1+1=rim+1 by omega] using pair.2)
    exact cycleFree (by simpa only [show p+d+1=rim+1 by omega] using pair.1)
  have absent0 : ¬Extends P := by
    rintro ⟨d,lo,hi,R,h,t⟩
    exact noGrowth ⟨d,lo,by omega,R,h,t⟩
  rcases routes G0 P minimum0 absent0 network (by omega) B.long pCap with
    ⟨i,j,gap,q,long,Q,fresh,enter,leave⟩ | small
  · obtain ⟨r,lo,hi,R,first,last,apart,shortest⟩:=OddFanMin.shorten G0 minimum0 margin B.long (by omega) lengthLo (by omega)
      P Q fresh noGrowth long
    have h : (P.vertex 0).val=T.path.vertex 0:=B.first
    have t : (P.vertex (Fin.last p)).val=T.path.vertex 1:=B.last
    have start : G0.Adj (P.vertex i) (R.vertex 0) := first.symm ▸ enter
    have finish : G0.Adj (R.vertex (Fin.last r)) (P.vertex j) := last.symm ▸ leave
    refine OddFanClose.close sound cat lengthHi minimum density degreeFloor pCap cycleFree deleted P R ?_ ?_ ?_ apart noGrowth
      shortest i j start finish lo hi gap
    · rw [h,t];exact T.path.step 0
    · rw [h];exact T.close.symm
    rw [t];exact T.path.step 1
  rcases BicycleLengthBound.path_length_cases (δ:=δ-1) G0 minimum0 P absent0 small with spanning|sparse
  · omega
  · omega


#print axioms triangle
end Erdos556External.OddFanEngine
