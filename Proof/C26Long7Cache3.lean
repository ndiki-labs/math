module
import all C26LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC26Long7
open C28LongRuleData C26LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r277 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31763993136⟩,⟨(1,5),31767733296⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(2,4),(2,5),1,31768871984⟩]⟩]⟩
private theorem ready277 : r277.valid (C28ChordBounds.chord 10141282173668590862302219337738)=true :=
  C28LongCover.complete r277 (C28ChordBounds.chord 10141282173668590862302219337738) (by decide +kernel) (C28LongCover.check_sound r277 (by decide +kernel))
theorem value277 : Target.{u} 7 10141282173668590862302219337738 10141282177210392746739425870062 :=
  C26LongNumeric.leaf r277 (by decide) (by decide) ready277 (by decide +kernel) (by decide +kernel)
theorem value294 : Target.{u} 7 10141282173668626891099238301706 10141436918534720805755632222446 :=
  C26LongNumeric.leaf r277 (by decide) (by decide) ready277 (by decide +kernel) (by decide +kernel)
theorem value359 : Target.{u} 7 10141282173668590862302219337754 10141282177210365725416539554046 :=
  C26LongNumeric.leaf r277 (by decide) (by decide) ready277 (by decide +kernel) (by decide +kernel)
private def r278 : Rule 7 := ⟨1,1985229328,5,414769,1,6,[⟨(1,3),31763609616⟩,⟨(1,4),31763993136⟩,⟨(1,5),31767733296⟩,⟨(1,6),31516075056⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31516213776⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[]⟩
private theorem ready278 : r278.valid (C28ChordBounds.chord 10141436916173501534836581728266)=true :=
  C28LongCover.complete r278 (C28ChordBounds.chord 10141436916173501534836581728266) (by decide +kernel) (C28LongCover.check_sound r278 (by decide +kernel))
theorem value278 : Target.{u} 7 10141436916173501534836581728266 10141436919715303419273788260590 :=
  C26LongNumeric.leaf r278 (by decide) (by decide) ready278 (by decide +kernel) (by decide +kernel)
private def r279 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31763993136⟩,⟨(1,5),31767733296⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767806736⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[]⟩
private theorem ready279 : r279.valid (C28ChordBounds.chord 10141282173668590862302219862026)=true :=
  C28LongCover.complete r279 (C28ChordBounds.chord 10141282173668590862302219862026) (by decide +kernel) (C28LongCover.check_sound r279 (by decide +kernel))
theorem value279 : Target.{u} 7 10141282173668590862302219862026 10141436919715303419273788784878 :=
  C26LongNumeric.leaf r279 (by decide) (by decide) ready279 (by decide +kernel) (by decide +kernel)
private def r280 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩,⟨[⟨(2,5),1985229328,2,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,5),(3,6),2,509276946960⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready280 : r280.valid (C28ChordBounds.chord 10141282173668626891030518824962)=true :=
  C28LongCover.complete r280 (C28ChordBounds.chord 10141282173668626891030518824962) (by decide +kernel) (C28LongCover.check_sound r280 (by decide +kernel))
theorem value280 : Target.{u} 7 10141282173668626891030518824962 10141436918534720805549473792238 :=
  C26LongNumeric.leaf r280 (by decide) (by decide) ready280 (by decide +kernel) (by decide +kernel)
private def r281 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,5),30943838736⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,4),(3,6),2,496443359760⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready281 : r281.valid (C28ChordBounds.chord 10141282174849218511747930128386)=true :=
  C28LongCover.complete r281 (C28ChordBounds.chord 10141282174849218511747930128386) (by decide +kernel) (C28LongCover.check_sound r281 (by decide +kernel))
theorem value281 : Target.{u} 7 10141282174849218511747930128386 10141436919715312426266885095662 :=
  C26LongNumeric.leaf r281 (by decide) (by decide) ready281 (by decide +kernel) (by decide +kernel)
private def r282 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),30945989136⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩]⟩
private theorem ready282 : r282.valid (C28ChordBounds.chord 10141282173668626891167957778434)=true :=
  C28LongCover.complete r282 (C28ChordBounds.chord 10141282173668626891167957778434) (by decide +kernel) (C28LongCover.check_sound r282 (by decide +kernel))
theorem value282 : Target.{u} 7 10141282173668626891167957778434 10141436919715312426404324049070 :=
  C26LongNumeric.leaf r282 (by decide) (by decide) ready282 (by decide +kernel) (by decide +kernel)
private def r283 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),30942566496⟩,⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,6),30945989136⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩]⟩
private theorem ready283 : r283.valid (C28ChordBounds.chord 10141282173668626891167957778498)=true :=
  C28LongCover.complete r283 (C28ChordBounds.chord 10141282173668626891167957778498) (by decide +kernel) (C28LongCover.check_sound r283 (by decide +kernel))
theorem value283 : Target.{u} 7 10141282173668626891167957778498 10141436919715312426404324049134 :=
  C26LongNumeric.leaf r283 (by decide) (by decide) ready283 (by decide +kernel) (by decide +kernel)
private def r284 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),30976279056⟩,⟨(2,5),31730270736⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩,⟨[⟨(3,6),1985229328,3,6⟩],[]⟩]⟩
private theorem ready284 : r284.valid (C28ChordBounds.chord 10141282173668644905429028306946)=true :=
  C28LongCover.complete r284 (C28ChordBounds.chord 10141282173668644905429028306946) (by decide +kernel) (C28LongCover.check_sound r284 (by decide +kernel))
theorem value284 : Target.{u} 7 10141282173668644905429028306946 10141436917354147199230571970798 :=
  C26LongNumeric.leaf r284 (by decide) (by decide) ready284 (by decide +kernel) (by decide +kernel)
private def r285 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),30976279056⟩,⟨(2,5),31730270736⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready285 : r285.valid (C28ChordBounds.chord 10141282176029828146863850913794)=true :=
  C28LongCover.complete r285 (C28ChordBounds.chord 10141282176029828146863850913794) (by decide +kernel) (C28LongCover.check_sound r285 (by decide +kernel))
theorem value285 : Target.{u} 7 10141282176029828146863850913794 10141436919715330440665394577646 :=
  C26LongNumeric.leaf r285 (by decide) (by decide) ready285 (by decide +kernel) (by decide +kernel)
private def r286 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),30976279056⟩,⟨(2,5),31730270736⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),30979412496⟩,⟨(5,6),31815119376⟩],[⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready286 : r286.valid (C28ChordBounds.chord 10141282173668644905566467260418)=true :=
  C28LongCover.complete r286 (C28ChordBounds.chord 10141282173668644905566467260418) (by decide +kernel) (C28LongCover.check_sound r286 (by decide +kernel))
theorem value286 : Target.{u} 7 10141282173668644905566467260418 10141436919715330440802833531118 :=
  C26LongNumeric.leaf r286 (by decide) (by decide) ready286 (by decide +kernel) (by decide +kernel)
private def r287 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,5),1985229328,2,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,5),(3,6),2,509276946960⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready287 : r287.valid (C28ChordBounds.chord 10141282173668635898229773565954)=true :=
  C28LongCover.complete r287 (C28ChordBounds.chord 10141282173668635898229773565954) (by decide +kernel) (C28LongCover.check_sound r287 (by decide +kernel))
theorem value287 : Target.{u} 7 10141282173668635898229773565954 10141436916173564585849853313258 :=
  C26LongNumeric.leaf r287 (by decide) (by decide) ready287 (by decide +kernel) (by decide +kernel)
private def r289 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31762710816⟩,⟨(1,6),30942855456⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(4,6),31814136336⟩],[⟨[⟨(3,6),1985229328,3,6⟩],[]⟩]⟩
private theorem ready289 : r289.valid (C28ChordBounds.chord 10141282173668635898229773565958)=true :=
  C28LongCover.complete r289 (C28ChordBounds.chord 10141282173668635898229773565958) (by decide +kernel) (C28LongCover.check_sound r289 (by decide +kernel))
theorem value289 : Target.{u} 7 10141282173668635898229773565958 10141436916173564585849854361838 :=
  C26LongNumeric.leaf r289 (by decide) (by decide) ready289 (by decide +kernel) (by decide +kernel)
private def r291 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,5),31745999376⟩,⟨(2,6),30958584336⟩,⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩],[⟨[⟨(3,6),1985229328,3,6⟩],[]⟩]⟩
private theorem ready291 : r291.valid (C28ChordBounds.chord 10141282174849227518947184869378)=true :=
  C28LongCover.complete r291 (C28ChordBounds.chord 10141282174849227518947184869378) (by decide +kernel) (C28LongCover.check_sound r291 (by decide +kernel))
theorem value291 : Target.{u} 7 10141282174849227518947184869378 10141436919715339447864649318638 :=
  C26LongNumeric.leaf r291 (by decide) (by decide) ready291 (by decide +kernel) (by decide +kernel)
private def r292 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31747880976⟩,⟨(1,4),31761582096⟩,⟨(1,5),31745792016⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,5),31745999376⟩,⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(4,5),31767933456⟩],[]⟩
private theorem ready292 : r292.valid (C28ChordBounds.chord 10141282174849191490287604858882)=true :=
  C28LongCover.complete r292 (C28ChordBounds.chord 10141282174849191490287604858882) (by decide +kernel) (C28LongCover.check_sound r292 (by decide +kernel))
theorem value292 : Target.{u} 7 10141282174849227519084623822850 10141436919715339448002088272110 :=
  C26LongNumeric.leaf r292 (by decide) (by decide) ready292 (by decide +kernel) (by decide +kernel)
private def r293 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31010931216⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩],[]⟩,⟨[⟨(2,5),1985229328,2,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(2,5),(4,6),2,495152628240⟩]⟩]⟩
private theorem ready293 : r293.valid (C28ChordBounds.chord 10141282173668626891099238301698)=true :=
  C28LongCover.complete r293 (C28ChordBounds.chord 10141282173668626891099238301698) (by decide +kernel) (C28LongCover.check_sound r293 (by decide +kernel))
theorem value293 : Target.{u} 7 10141282173668626891099238301698 10141436918534720805755632222438 :=
  C26LongNumeric.leaf r293 (by decide) (by decide) ready293 (by decide +kernel) (by decide +kernel)
private def r295 : Rule 7 := ⟨1,1985229328,5,414497,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,5),30908241936⟩,⟨(1,6),30908180496⟩,⟨(2,3),31763694096⟩,⟨(2,5),30943838736⟩,⟨(2,6),30942855696⟩,⟨(3,5),31748272656⟩,⟨(3,6),31010931216⟩,⟨(5,6),31815119376⟩],[]⟩
private theorem ready295 : r295.valid (C28ChordBounds.chord 10141282174849218511816649605122)=true :=
  C28LongCover.complete r295 (C28ChordBounds.chord 10141282174849218511816649605122) (by decide +kernel) (C28LongCover.check_sound r295 (by decide +kernel))
theorem value295 : Target.{u} 7 10141282174849218511816649605122 10141436919715312426473043525870 :=
  C26LongNumeric.leaf r295 (by decide) (by decide) ready295 (by decide +kernel) (by decide +kernel)
private def r296 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31762565136⟩,⟨(1,6),30908180496⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813091856⟩,⟨(4,6),31814136336⟩],[]⟩
private theorem ready296 : r296.valid (C28ChordBounds.chord 10141282173668635898298493042690)=true :=
  C28LongCover.complete r296 (C28ChordBounds.chord 10141282173668635898298493042690) (by decide +kernel) (C28LongCover.check_sound r296 (by decide +kernel))
theorem value296 : Target.{u} 7 10141282173668635898298493042690 10141436919715321433672298266862 :=
  C26LongNumeric.leaf r296 (by decide) (by decide) ready296 (by decide +kernel) (by decide +kernel)
private def r297 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,5),31728097296⟩,⟨(1,6),30908180496⟩,⟨(2,3),31763694096⟩,⟨(2,4),30976279056⟩,⟨(2,5),31730270736⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31010931216⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,4),1985229328,1,4⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready297 : r297.valid (C28ChordBounds.chord 10141282173668644905497747783682)=true :=
  C28LongCover.complete r297 (C28ChordBounds.chord 10141282173668644905497747783682) (by decide +kernel) (C28LongCover.check_sound r297 (by decide +kernel))
theorem value297 : Target.{u} 7 10141282173668644905497747783682 10141436919715339448070807748846 :=
  C26LongNumeric.leaf r297 (by decide) (by decide) ready297 (by decide +kernel) (by decide +kernel)
private def r298 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,7),32267133456⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩,⟨[⟨(3,6),1985229328,3,6⟩,⟨(4,7),1985229328,4,7⟩],[⟨(3,6),(4,7),2,520855499280⟩]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready298 : r298.valid (C28ChordBounds.chord 10141282173668590862508377767938)=true :=
  C28LongCover.complete r298 (C28ChordBounds.chord 10141282173668590862508377767938) (by decide +kernel) (C28LongCover.check_sound r298 (by decide +kernel))
theorem value298 : Target.{u} 7 10141282173668590862508377767938 10141282173668590863264306168046 :=
  C26LongNumeric.leaf r298 (by decide) (by decide) ready298 (by decide +kernel) (by decide +kernel)
private def r299 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(3,7),32267133456⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(5,7),32302707216⟩,⟨(6,7),32318435856⟩],[⟨[⟨(3,6),1985229328,3,6⟩,⟨(4,7),1985229328,4,7⟩],[⟨(3,6),(4,7),2,520855499280⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready299 : r299.valid (C28ChordBounds.chord 10141282174849182483225789071362)=true :=
  C28LongCover.complete r299 (C28ChordBounds.chord 10141282174849182483225789071362) (by decide +kernel) (C28LongCover.check_sound r299 (by decide +kernel))
theorem value299 : Target.{u} 7 10141282174849182483225789071362 10141282174849182483981717471470 :=
  C26LongNumeric.leaf r299 (by decide) (by decide) ready299 (by decide +kernel) (by decide +kernel)
private def r300 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,6),31477752336⟩,⟨(3,7),32267133456⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,7),1985229328,4,7⟩],[⟨(3,5),(4,7),2,520823857680⟩]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready300 : r300.valid (C28ChordBounds.chord 10141436916173501535042740158466)=true :=
  C28LongCover.complete r300 (C28ChordBounds.chord 10141436916173501535042740158466) (by decide +kernel) (C28LongCover.check_sound r300 (by decide +kernel))
theorem value300 : Target.{u} 7 10141436916173501535042740158466 10141436917354093156516079861934 :=
  C26LongNumeric.leaf r300 (by decide) (by decide) ready300 (by decide +kernel) (by decide +kernel)
private def r301 : Rule 7 := ⟨1,1985229328,5,414769,1,6,[⟨(1,3),31477731936⟩,⟨(1,4),31509923856⟩,⟨(1,5),31712368656⟩,⟨(1,6),31477360656⟩,⟨(3,4),31764001296⟩,⟨(3,6),31477752336⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready301 : r301.valid (C28ChordBounds.chord 10141436916173501535042740158530)=true :=
  C28LongCover.complete r301 (C28ChordBounds.chord 10141436916173501535042740158530) (by decide +kernel) (C28LongCover.check_sound r301 (by decide +kernel))
theorem value301 : Target.{u} 7 10141436916173501535042740158530 10141436917354093156516079861998 :=
  C26LongNumeric.leaf r301 (by decide) (by decide) ready301 (by decide +kernel) (by decide +kernel)
private def r302 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,7),32267133456⟩,⟨(4,5),31767933456⟩,⟨(4,7),32285012496⟩,⟨(5,6),31815119376⟩,⟨(5,7),32300556816⟩,⟨(6,7),32318435856⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩,⟨[⟨(3,6),1985229328,3,6⟩],[]⟩]⟩
private theorem ready302 : r302.valid (C28ChordBounds.chord 10141282173668608876906887249922)=true :=
  C28LongCover.complete r302 (C28ChordBounds.chord 10141282173668608876906887249922) (by decide +kernel) (C28LongCover.check_sound r302 (by decide +kernel))
theorem value302 : Target.{u} 7 10141282173668608876906887249922 10141282174849200498380225904878 :=
  C26LongNumeric.leaf r302 (by decide) (by decide) ready302 (by decide +kernel) (by decide +kernel)
private def r303 : Rule 7 := ⟨1,1985229328,5,480306,2,7,[⟨(2,3),31763694096⟩,⟨(2,5),31730270736⟩,⟨(2,7),32249369616⟩,⟨(3,4),31764001296⟩,⟨(3,5),31712629776⟩,⟨(3,7),32267133456⟩,⟨(4,5),31767933456⟩,⟨(4,7),32285012496⟩,⟨(5,7),32300556816⟩],[⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready303 : r303.valid (C28ChordBounds.chord 10141282173668608876906888298498)=true :=
  C28LongCover.complete r303 (C28ChordBounds.chord 10141282173668608876906888298498) (by decide +kernel) (C28LongCover.check_sound r303 (by decide +kernel))
theorem value303 : Target.{u} 7 10141282173668608876906888298498 10141282174849200498380226953454 :=
  C26LongNumeric.leaf r303 (by decide) (by decide) ready303 (by decide +kernel) (by decide +kernel)
private def r304 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),31509923856⟩,⟨(1,5),31712368656⟩,⟨(1,6),31477360656⟩,⟨(2,3),31763694096⟩,⟨(2,4),31511052816⟩,⟨(2,5),31730270736⟩,⟨(2,6),31477629456⟩,⟨(3,4),31764001296⟩,⟨(3,6),31477752336⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready304 : r304.valid (C28ChordBounds.chord 10141436916173519549441249640450)=true :=
  C28LongCover.complete r304 (C28ChordBounds.chord 10141436916173519549441249640450) (by decide +kernel) (C28LongCover.check_sound r304 (by decide +kernel))
theorem value304 : Target.{u} 7 10141436916173519549441249640450 10141436917354111170914589343982 :=
  C26LongNumeric.leaf r304 (by decide) (by decide) ready304 (by decide +kernel) (by decide +kernel)
private def r305 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,4),31712430096⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,3),(2,5),2,507499526160⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready305 : r305.valid (C28ChordBounds.chord 10141282173668599869707632508930)=true :=
  C28LongCover.complete r305 (C28ChordBounds.chord 10141282173668599869707632508930) (by decide +kernel) (C28LongCover.check_sound r305 (by decide +kernel))
theorem value305 : Target.{u} 7 10141282173668599869707632508930 10141436917354120178045111501038 :=
  C26LongNumeric.leaf r305 (by decide) (by decide) ready305 (by decide +kernel) (by decide +kernel)
private def r306 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,3),30373397376⟩,⟨(0,4),30373393536⟩,⟨(1,2),31763671056⟩,⟨(1,4),31712430096⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩]⟩
private theorem ready306 : r306.valid (C28ChordBounds.chord 10141282173668599869707640897538)=true :=
  C28LongCover.complete r306 (C28ChordBounds.chord 10141282173668599869707640897538) (by decide +kernel) (C28LongCover.check_sound r306 (by decide +kernel))
theorem value306 : Target.{u} 7 10141282173668599869707640897538 10141436917354120178045119889646 :=
  C26LongNumeric.leaf r306 (by decide) (by decide) ready306 (by decide +kernel) (by decide +kernel)
private def r307 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31762565136⟩,⟨(1,5),31713351696⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,5),1985229328,2,5⟩],[]⟩]⟩
private theorem ready307 : r307.valid (C28ChordBounds.chord 10141282173668599869776351985666)=true :=
  C28LongCover.complete r307 (C28ChordBounds.chord 10141282173668599869776351985666) (by decide +kernel) (C28LongCover.check_sound r307 (by decide +kernel))
theorem value307 : Target.{u} 7 10141282173668599869776351985666 10141436917354120178113839366382 :=
  C26LongNumeric.leaf r307 (by decide) (by decide) ready307 (by decide +kernel) (by decide +kernel)
private def r308 : Rule 7 := ⟨1,1985229328,5,344592,0,5,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,4),31710205056⟩,⟨(0,5),31710201216⟩,⟨(1,2),31763671056⟩,⟨(1,4),31712430096⟩,⟨(1,5),31712368656⟩,⟨(2,4),31762711056⟩,⟨(2,5),31717671696⟩,⟨(4,5),31767933456⟩],[]⟩
private theorem ready308 : r308.valid (C28ChordBounds.chord 10141282173668599869707633033218)=true :=
  C28LongCover.complete r308 (C28ChordBounds.chord 10141282173668599869707633033218) (by decide +kernel) (C28LongCover.check_sound r308 (by decide +kernel))
theorem value308 : Target.{u} 7 10141282173668599869707633033218 10141436917354120178113839890670 :=
  C26LongNumeric.leaf r308 (by decide) (by decide) ready308 (by decide +kernel) (by decide +kernel)
private def r309 : Rule 7 := ⟨1,1985229328,6,5517840,0,5,[⟨(0,1),31763669376⟩,⟨(0,4),31694476416⟩,⟨(0,5),31694472576⟩,⟨(1,2),31763671056⟩,⟨(1,4),31712430096⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(2,5),1985229328,2,5⟩],[⟨(0,3),(2,5),2,507117912960⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready309 : r309.valid (C28ChordBounds.chord 10141282173668599869707636703234)=true :=
  C28LongCover.complete r309 (C28ChordBounds.chord 10141282173668599869707636703234) (by decide +kernel) (C28LongCover.check_sound r309 (by decide +kernel))
theorem value309 : Target.{u} 7 10141282173668599869707636703234 10141436917354120178113844084974 :=
  C26LongNumeric.leaf r309 (by decide) (by decide) ready309 (by decide +kernel) (by decide +kernel)
private def r310 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31228835856⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31197585936⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready310 : r310.valid (C28ChordBounds.chord 10141282176029774103943200374786)=true :=
  C28LongCover.complete r310 (C28ChordBounds.chord 10141282176029774103943200374786) (by decide +kernel) (C28LongCover.check_sound r310 (by decide +kernel))
theorem value310 : Target.{u} 7 10141282176029774103943200374786 10141436919715294412211972473062 :=
  C26LongNumeric.leaf r310 (by decide) (by decide) ready310 (by decide +kernel) (by decide +kernel)
private def r311 : Rule 7 := ⟨1,1985229328,5,414769,1,6,[⟨(1,3),31228835856⟩,⟨(1,4),31761582096⟩,⟨(1,5),31712368656⟩,⟨(1,6),31191296016⟩,⟨(3,4),31764001296⟩,⟨(3,5),31197585936⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready311 : r311.valid (C28ChordBounds.chord 10141282176029774104080639328258)=true :=
  C28LongCover.complete r311 (C28ChordBounds.chord 10141282176029774104080639328258) (by decide +kernel) (C28LongCover.check_sound r311 (by decide +kernel))
theorem value311 : Target.{u} 7 10141282176029774104080639328258 10141436919715294412349411426534 :=
  C26LongNumeric.leaf r311 (by decide) (by decide) ready311 (by decide +kernel) (by decide +kernel)
private def r312 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31228835856⟩,⟨(1,4),31763993136⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31197585936⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(2,4),(2,5),1,31768871984⟩]⟩]⟩
private theorem ready312 : r312.valid (C28ChordBounds.chord 10141282176029774103943200374794)=true :=
  C28LongCover.complete r312 (C28ChordBounds.chord 10141282176029774103943200374794) (by decide +kernel) (C28LongCover.check_sound r312 (by decide +kernel))
theorem value312 : Target.{u} 7 10141282176029774103943200374794 10141436919715294412349411426542 :=
  C26LongNumeric.leaf r312 (by decide) (by decide) ready312 (by decide +kernel) (by decide +kernel)
private def r313 : Rule 7 := ⟨1,1985229328,5,414769,1,6,[⟨(1,3),31228835856⟩,⟨(1,4),31712430096⟩,⟨(1,5),31712368656⟩,⟨(1,6),31225702416⟩,⟨(3,4),31764001296⟩,⟨(3,5),31197585936⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩],[]⟩
private theorem ready313 : r313.valid (C28ChordBounds.chord 10141282176029783111142455115778)=true :=
  C28LongCover.complete r313 (C28ChordBounds.chord 10141282176029783111142455115778) (by decide +kernel) (C28LongCover.check_sound r313 (by decide +kernel))
theorem value313 : Target.{u} 7 10141282176029783111142455115778 10141436919715303419548666167534 :=
  C26LongNumeric.leaf r313 (by decide) (by decide) ready313 (by decide +kernel) (by decide +kernel)
private def r314 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31228835856⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31717671696⟩,⟨(2,6),31229223696⟩,⟨(3,4),31764001296⟩,⟨(3,5),31197585936⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,4),1985229328,1,4⟩],[]⟩,⟨[⟨(1,6),1951802128,1,4⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready314 : r314.valid (C28ChordBounds.chord 10141282176029774103943200899074)=true :=
  C28LongCover.complete r314 (C28ChordBounds.chord 10141282176029774103943200899074) (by decide +kernel) (C28LongCover.check_sound r314 (by decide +kernel))
theorem value314 : Target.{u} 7 10141282176029774103943200899074 10141436919715303419548666691822 :=
  C26LongNumeric.leaf r314 (by decide) (by decide) ready314 (by decide +kernel) (by decide +kernel)
private def r315 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),30910269456⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,6),1933926928,1,3⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,6),(2,5),2,495088461840⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩,⟨[⟨(3,6),1985229328,3,6⟩],[]⟩]⟩
private theorem ready315 : r315.valid (C28ChordBounds.chord 10141282173668626891305396731906)=true :=
  C28LongCover.complete r315 (C28ChordBounds.chord 10141282173668626891305396731906) (by decide +kernel) (C28LongCover.check_sound r315 (by decide +kernel))
theorem value315 : Target.{u} 7 10141282173668626891305396731906 10141436919715339448276965654766 :=
  C26LongNumeric.leaf r315 (by decide) (by decide) ready315 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC26Long7
