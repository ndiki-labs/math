module
import all Odd32FanPairBudget

namespace Erdos556External.Odd32FanCarriers
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
set_option autoImplicit false
universe u

set_option maxHeartbeats 1200000 in
private theorem forward {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (x y z u v : V) (noStandard : ¬Extends P)
    (xo : ∀ i,P.vertex i≠x) (yo : ∀ i,P.vertex i≠y) (zo : ∀ i,P.vertex i≠z)
    (uo : ∀ i,P.vertex i≠u) (vo : ∀ i,P.vertex i≠v)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (uv : u≠v)
    (xv : x≠v) (yu : y≠u) (zu : z≠u)
    (xu : G.Adj x u) (yv : G.Adj y v) (uy : G.Adj u y)
    (uz : G.Adj u z) (zv : G.Adj z v)
    (i j : Fin (p+1)) (left : i.val+2≤j.val) (right : j.val≤ i.val+5)
    (first : G.Adj x (P.vertex i)) (last : G.Adj y (P.vertex j)) : False := by
  classical
  by_cases short : j.val≤ i.val+3
  · let R : Path G.Adj (2+1) :=
      Erdos556.IndexedPaths.ofList [x,u,y] ⟨by simp [G.ne_of_adj xu,xy,Ne.symm yu],
        .cons xu (.cons uy (.single y))⟩ rfl
    apply noStandard (bridge_detour P R ?_ i j (by omega) left short first.symm last)
    intro a b
    change P.vertex a≠[x,u,y][b.val]
    fin_cases b
    · exact xo a
    · exact uo a
    · exact yo a
  let R : Path G.Adj (4+1) :=
    Erdos556.IndexedPaths.ofList [x,u,z,v,y]
      ⟨by simp [G.ne_of_adj xu,xz,xv,xy,Ne.symm zu,uv,Ne.symm yu,G.ne_of_adj zv,
        Ne.symm yz,Ne.symm (G.ne_of_adj yv)],
       .cons xu (.cons uz (.cons zv (.cons yv.symm (.single y))))⟩ rfl
  apply noStandard (bridge_detour P R ?_ i j (by omega) (by omega) right first.symm last)
  intro a b
  change P.vertex a≠[x,u,z,v,y][b.val]
  fin_cases b
  · exact xo a
  · exact uo a
  · exact zo a
  · exact vo a
  · exact yo a

theorem bound {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (x y z u v : V) (long : 17≤p) (noStandard : ¬Extends P)
    (xo : ∀ i,P.vertex i≠x) (yo : ∀ i,P.vertex i≠y) (zo : ∀ i,P.vertex i≠z)
    (uo : ∀ i,P.vertex i≠u) (vo : ∀ i,P.vertex i≠v)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (uv : u≠v)
    (xu : G.Adj x u) (yu : G.Adj y u) (zu : G.Adj z u)
    (xv : G.Adj x v) (yv : G.Adj y v) (zv : G.Adj z v) :
    contacts P x+contacts P y≤(p+2)/2 := by
  apply Odd32FanPairBudget.bound G P x y long xo yo noStandard
  intro i j lo hi cross
  rcases cross with ⟨first,last⟩|⟨first,last⟩
  · exact forward G P x y z u v noStandard xo yo zo uo vo xy xz yz uv
      (G.ne_of_adj xv) (G.ne_of_adj yu) (G.ne_of_adj zu) xu yv yu.symm zu.symm zv
      i j lo hi first last
  · exact forward G P y x z u v noStandard yo xo zo uo vo xy.symm yz xz uv
      (G.ne_of_adj yv) (G.ne_of_adj xu) (G.ne_of_adj zu) yu xv xu.symm zu.symm zv
      i j lo hi first last

#print axioms bound
end Erdos556External.Odd32FanCarriers
