module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 66. -/
namespace Erdos556External.Even47ProfileData66

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<263 then
    if s<131 then
      if s<65 then
        if s<32 then
          if s<16 then
            if s<8 then
              if s<4 then
                if s<2 then
                  0+0*(s-0)
                else
                  1+2*(s-2)
              else
                if s<6 then
                  6+4*(s-4)
                else
                  15+6*(s-6)
            else
              if s<12 then
                if s<10 then
                  28+8*(s-8)
                else
                  45+10*(s-10)
              else
                if s<14 then
                  66+12*(s-12)
                else
                  91+14*(s-14)
          else
            if s<24 then
              if s<20 then
                if s<18 then
                  120+16*(s-16)
                else
                  153+18*(s-18)
              else
                if s<22 then
                  190+20*(s-20)
                else
                  231+22*(s-22)
            else
              if s<28 then
                if s<26 then
                  276+24*(s-24)
                else
                  325+26*(s-26)
              else
                if s<30 then
                  378+28*(s-28)
                else
                  435+30*(s-30)
        else
          if s<48 then
            if s<40 then
              if s<36 then
                if s<34 then
                  496+32*(s-32)
                else
                  561+34*(s-34)
              else
                if s<38 then
                  630+36*(s-36)
                else
                  703+38*(s-38)
            else
              if s<44 then
                if s<42 then
                  780+40*(s-40)
                else
                  861+42*(s-42)
              else
                if s<46 then
                  946+44*(s-44)
                else
                  1035+46*(s-46)
          else
            if s<56 then
              if s<52 then
                if s<50 then
                  1128+48*(s-48)
                else
                  1225+50*(s-50)
              else
                if s<54 then
                  1326+52*(s-52)
                else
                  1431+54*(s-54)
            else
              if s<60 then
                if s<58 then
                  1540+56*(s-56)
                else
                  1653+58*(s-58)
              else
                if s<62 then
                  1770+60*(s-60)
                else
                  if s<63 then
                    1891
                  else
                    1953+63*(s-63)
      else
        if s<98 then
          if s<81 then
            if s<73 then
              if s<69 then
                if s<67 then
                  2080+65*(s-65)
                else
                  2211+67*(s-67)
              else
                if s<71 then
                  2346+69*(s-69)
                else
                  2485+71*(s-71)
            else
              if s<77 then
                if s<75 then
                  2628+73*(s-73)
                else
                  2775+75*(s-75)
              else
                if s<79 then
                  2926+77*(s-77)
                else
                  3081+79*(s-79)
          else
            if s<89 then
              if s<85 then
                if s<83 then
                  3240+81*(s-81)
                else
                  3403+83*(s-83)
              else
                if s<87 then
                  3570+85*(s-85)
                else
                  3741+87*(s-87)
            else
              if s<93 then
                if s<91 then
                  3916+89*(s-89)
                else
                  4095+91*(s-91)
              else
                if s<95 then
                  4278+93*(s-93)
                else
                  if s<96 then
                    4465
                  else
                    4560+96*(s-96)
        else
          if s<114 then
            if s<106 then
              if s<102 then
                if s<100 then
                  4753+98*(s-98)
                else
                  4950+100*(s-100)
              else
                if s<104 then
                  5151+102*(s-102)
                else
                  5356+104*(s-104)
            else
              if s<110 then
                if s<108 then
                  5565+106*(s-106)
                else
                  5778+108*(s-108)
              else
                if s<112 then
                  5995+110*(s-110)
                else
                  6216+112*(s-112)
          else
            if s<122 then
              if s<118 then
                if s<116 then
                  6441+114*(s-114)
                else
                  6670+116*(s-116)
              else
                if s<120 then
                  6903+118*(s-118)
                else
                  7140+120*(s-120)
            else
              if s<126 then
                if s<124 then
                  7381+122*(s-122)
                else
                  7626+124*(s-124)
              else
                if s<128 then
                  7875+126*(s-126)
                else
                  if s<129 then
                    8128
                  else
                    8256+129*(s-129)
    else
      if s<197 then
        if s<164 then
          if s<147 then
            if s<139 then
              if s<135 then
                if s<133 then
                  8515+1*(s-131)
                else
                  8518+3*(s-133)
              else
                if s<137 then
                  8525+5*(s-135)
                else
                  8536+7*(s-137)
            else
              if s<143 then
                if s<141 then
                  8551+9*(s-139)
                else
                  8570+11*(s-141)
              else
                if s<145 then
                  8593+13*(s-143)
                else
                  8620+15*(s-145)
          else
            if s<155 then
              if s<151 then
                if s<149 then
                  8651+17*(s-147)
                else
                  8686+19*(s-149)
              else
                if s<153 then
                  8725+21*(s-151)
                else
                  8768+23*(s-153)
            else
              if s<159 then
                if s<157 then
                  8815+25*(s-155)
                else
                  8866+27*(s-157)
              else
                if s<161 then
                  8921+29*(s-159)
                else
                  if s<162 then
                    8980
                  else
                    9011+32*(s-162)
        else
          if s<180 then
            if s<172 then
              if s<168 then
                if s<166 then
                  9076+34*(s-164)
                else
                  9145+36*(s-166)
              else
                if s<170 then
                  9218+38*(s-168)
                else
                  9295+40*(s-170)
            else
              if s<176 then
                if s<174 then
                  9376+42*(s-172)
                else
                  9461+44*(s-174)
              else
                if s<178 then
                  9550+46*(s-176)
                else
                  9643+48*(s-178)
          else
            if s<188 then
              if s<184 then
                if s<182 then
                  9740+50*(s-180)
                else
                  9841+52*(s-182)
              else
                if s<186 then
                  9946+54*(s-184)
                else
                  10055+56*(s-186)
            else
              if s<192 then
                if s<190 then
                  10168+58*(s-188)
                else
                  10285+60*(s-190)
              else
                if s<194 then
                  10406+62*(s-192)
                else
                  if s<195 then
                    10531
                  else
                    10595+65*(s-195)
      else
        if s<230 then
          if s<213 then
            if s<205 then
              if s<201 then
                if s<199 then
                  10726+67*(s-197)
                else
                  10861+69*(s-199)
              else
                if s<203 then
                  11000+71*(s-201)
                else
                  11143+73*(s-203)
            else
              if s<209 then
                if s<207 then
                  11290+75*(s-205)
                else
                  11441+77*(s-207)
              else
                if s<211 then
                  11596+79*(s-209)
                else
                  11755+81*(s-211)
          else
            if s<221 then
              if s<217 then
                if s<215 then
                  11918+83*(s-213)
                else
                  12085+85*(s-215)
              else
                if s<219 then
                  12256+87*(s-217)
                else
                  12431+89*(s-219)
            else
              if s<225 then
                if s<223 then
                  12610+91*(s-221)
                else
                  12793+93*(s-223)
              else
                if s<227 then
                  12980+95*(s-225)
                else
                  if s<228 then
                    13171
                  else
                    13268+98*(s-228)
        else
          if s<246 then
            if s<238 then
              if s<234 then
                if s<232 then
                  13465+100*(s-230)
                else
                  13666+102*(s-232)
              else
                if s<236 then
                  13871+104*(s-234)
                else
                  14080+106*(s-236)
            else
              if s<242 then
                if s<240 then
                  14293+108*(s-238)
                else
                  14510+110*(s-240)
              else
                if s<244 then
                  14731+112*(s-242)
                else
                  14956+114*(s-244)
          else
            if s<254 then
              if s<250 then
                if s<248 then
                  15185+116*(s-246)
                else
                  15418+118*(s-248)
              else
                if s<252 then
                  15655+120*(s-250)
                else
                  15896+122*(s-252)
            else
              if s<258 then
                if s<256 then
                  16141+124*(s-254)
                else
                  16390+126*(s-256)
              else
                if s<260 then
                  16643+128*(s-258)
                else
                  if s<261 then
                    16900
                  else
                    17030+131*(s-261)
  else
    if s<394 then
      if s<328 then
        if s<295 then
          if s<279 then
            if s<271 then
              if s<267 then
                if s<265 then
                  17381+71*(s-263)
                else
                  17524+72*(s-265)
              else
                if s<269 then
                  17668+72*(s-267)
                else
                  17813+73*(s-269)
            else
              if s<275 then
                if s<273 then
                  17959+73*(s-271)
                else
                  18106+74*(s-273)
              else
                if s<277 then
                  18254+74*(s-275)
                else
                  18403+75*(s-277)
          else
            if s<287 then
              if s<283 then
                if s<281 then
                  18553+75*(s-279)
                else
                  18704+76*(s-281)
              else
                if s<285 then
                  18856+76*(s-283)
                else
                  19009+77*(s-285)
            else
              if s<291 then
                if s<289 then
                  19163+77*(s-287)
                else
                  19318+78*(s-289)
              else
                if s<293 then
                  19474+78*(s-291)
                else
                  19631+79*(s-293)
        else
          if s<311 then
            if s<303 then
              if s<299 then
                if s<297 then
                  19789+79*(s-295)
                else
                  19948+80*(s-297)
              else
                if s<301 then
                  20108+80*(s-299)
                else
                  20269+81*(s-301)
            else
              if s<307 then
                if s<305 then
                  20431+81*(s-303)
                else
                  20594+82*(s-305)
              else
                if s<309 then
                  20758+82*(s-307)
                else
                  20923+83*(s-309)
          else
            if s<319 then
              if s<315 then
                if s<313 then
                  21089+83*(s-311)
                else
                  21256+84*(s-313)
              else
                if s<317 then
                  21424+84*(s-315)
                else
                  21593+85*(s-317)
            else
              if s<323 then
                if s<321 then
                  21763+85*(s-319)
                else
                  21934+86*(s-321)
              else
                if s<325 then
                  22106+86*(s-323)
                else
                  22279+87*(s-325)
      else
        if s<361 then
          if s<344 then
            if s<336 then
              if s<332 then
                22540+88*(s-328)
              else
                22892+89*(s-332)
            else
              if s<340 then
                23248+90*(s-336)
              else
                23608+91*(s-340)
          else
            if s<352 then
              if s<348 then
                23972+92*(s-344)
              else
                24340+93*(s-348)
            else
              if s<356 then
                24712+94*(s-352)
              else
                25088+95*(s-356)
        else
          if s<377 then
            if s<369 then
              if s<365 then
                25564+96*(s-361)
              else
                25949+97*(s-365)
            else
              if s<373 then
                26338+98*(s-369)
              else
                26731+99*(s-373)
          else
            if s<385 then
              if s<381 then
                27128+100*(s-377)
              else
                27529+101*(s-381)
            else
              if s<389 then
                27934+102*(s-385)
              else
                if s<391 then
                  28343+103*(s-389)
                else
                  if s<392 then
                    28549
                  else
                    28652+104*(s-392)
    else
      if s<460 then
        if s<427 then
          if s<410 then
            if s<402 then
              if s<398 then
                if s<396 then
                  28860+104*(s-394)
                else
                  29068+105*(s-396)
              else
                if s<400 then
                  29278+105*(s-398)
                else
                  29488+106*(s-400)
            else
              if s<406 then
                if s<404 then
                  29700+106*(s-402)
                else
                  29912+107*(s-404)
              else
                if s<408 then
                  30126+107*(s-406)
                else
                  30340+108*(s-408)
          else
            if s<418 then
              if s<414 then
                if s<412 then
                  30556+108*(s-410)
                else
                  30772+109*(s-412)
              else
                if s<416 then
                  30990+109*(s-414)
                else
                  31208+110*(s-416)
            else
              if s<422 then
                if s<420 then
                  31428+110*(s-418)
                else
                  31648+111*(s-420)
              else
                if s<424 then
                  31870+111*(s-422)
                else
                  32092+112*(s-424)
        else
          if s<443 then
            if s<435 then
              if s<431 then
                if s<429 then
                  32428+112*(s-427)
                else
                  32653+113*(s-429)
              else
                if s<433 then
                  32879+113*(s-431)
                else
                  33106+114*(s-433)
            else
              if s<439 then
                if s<437 then
                  33334+114*(s-435)
                else
                  33563+115*(s-437)
              else
                if s<441 then
                  33793+115*(s-439)
                else
                  34024+116*(s-441)
          else
            if s<451 then
              if s<447 then
                if s<445 then
                  34256+116*(s-443)
                else
                  34489+117*(s-445)
              else
                if s<449 then
                  34723+117*(s-447)
                else
                  34958+118*(s-449)
            else
              if s<455 then
                if s<453 then
                  35194+118*(s-451)
                else
                  35431+119*(s-453)
              else
                if s<457 then
                  35669+119*(s-455)
                else
                  35908+120*(s-457)
      else
        if s<493 then
          if s<476 then
            if s<468 then
              if s<464 then
                36268+121*(s-460)
              else
                36752+122*(s-464)
            else
              if s<472 then
                37240+123*(s-468)
              else
                37732+124*(s-472)
          else
            if s<484 then
              if s<480 then
                38228+125*(s-476)
              else
                38728+126*(s-480)
            else
              if s<488 then
                39232+127*(s-484)
              else
                39740+128*(s-488)
        else
          if s<509 then
            if s<501 then
              if s<497 then
                40381+129*(s-493)
              else
                40898+130*(s-497)
            else
              if s<505 then
                41419+131*(s-501)
              else
                41944+132*(s-505)
          else
            if s<517 then
              if s<513 then
                42473+133*(s-509)
              else
                if s<515 then
                  43006+139*(s-513)
                else
                  43288+143*(s-515)
            else
              if s<521 then
                43575+144*(s-517)
              else
                44152+145*(s-521)

private theorem slice_0 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 526 32 (row 66 values) 16=true := by decide +kernel

private theorem rows : (List.range (order 66+1)).all (row 66 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<17 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15
  · exact slice_16

theorem profile : Nonempty (Profile 66) :=
  profile_from_rows 66 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData66
