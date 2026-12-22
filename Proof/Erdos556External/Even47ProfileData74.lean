module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 74. -/
namespace Erdos556External.Even47ProfileData74

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<295 then
    if s<147 then
      if s<73 then
        if s<36 then
          if s<18 then
            if s<9 then
              if s<4 then
                if s<2 then
                  0+0*(s-0)
                else
                  1+2*(s-2)
              else
                if s<6 then
                  6+4*(s-4)
                else
                  if s<7 then
                    15
                  else
                    21+7*(s-7)
            else
              if s<13 then
                if s<11 then
                  36+9*(s-9)
                else
                  55+11*(s-11)
              else
                if s<15 then
                  78+13*(s-13)
                else
                  if s<16 then
                    105
                  else
                    120+16*(s-16)
          else
            if s<27 then
              if s<22 then
                if s<20 then
                  153+18*(s-18)
                else
                  190+20*(s-20)
              else
                if s<24 then
                  231+22*(s-22)
                else
                  if s<25 then
                    276
                  else
                    300+25*(s-25)
            else
              if s<31 then
                if s<29 then
                  351+27*(s-27)
                else
                  406+29*(s-29)
              else
                if s<33 then
                  465+31*(s-31)
                else
                  if s<34 then
                    528
                  else
                    561+34*(s-34)
        else
          if s<54 then
            if s<45 then
              if s<40 then
                if s<38 then
                  630+36*(s-36)
                else
                  703+38*(s-38)
              else
                if s<42 then
                  780+40*(s-40)
                else
                  if s<43 then
                    861
                  else
                    903+43*(s-43)
            else
              if s<49 then
                if s<47 then
                  990+45*(s-45)
                else
                  1081+47*(s-47)
              else
                if s<51 then
                  1176+49*(s-49)
                else
                  if s<52 then
                    1275
                  else
                    1326+52*(s-52)
          else
            if s<63 then
              if s<58 then
                if s<56 then
                  1431+54*(s-54)
                else
                  1540+56*(s-56)
              else
                if s<60 then
                  1653+58*(s-58)
                else
                  if s<61 then
                    1770
                  else
                    1830+61*(s-61)
            else
              if s<68 then
                if s<65 then
                  1953+63*(s-63)
                else
                  if s<66 then
                    2080
                  else
                    2145+66*(s-66)
              else
                if s<70 then
                  2278+68*(s-68)
                else
                  if s<71 then
                    2415
                  else
                    2485+71*(s-71)
      else
        if s<110 then
          if s<91 then
            if s<82 then
              if s<77 then
                if s<75 then
                  2628+73*(s-73)
                else
                  2775+75*(s-75)
              else
                if s<79 then
                  2926+77*(s-77)
                else
                  if s<80 then
                    3081
                  else
                    3160+80*(s-80)
            else
              if s<86 then
                if s<84 then
                  3321+82*(s-82)
                else
                  3486+84*(s-84)
              else
                if s<88 then
                  3655+86*(s-86)
                else
                  if s<89 then
                    3828
                  else
                    3916+89*(s-89)
          else
            if s<100 then
              if s<95 then
                if s<93 then
                  4095+91*(s-91)
                else
                  4278+93*(s-93)
              else
                if s<97 then
                  4465+95*(s-95)
                else
                  if s<98 then
                    4656
                  else
                    4753+98*(s-98)
            else
              if s<105 then
                if s<102 then
                  4950+100*(s-100)
                else
                  if s<103 then
                    5151
                  else
                    5253+103*(s-103)
              else
                if s<107 then
                  5460+105*(s-105)
                else
                  if s<108 then
                    5671
                  else
                    5778+108*(s-108)
        else
          if s<128 then
            if s<119 then
              if s<114 then
                if s<112 then
                  5995+110*(s-110)
                else
                  6216+112*(s-112)
              else
                if s<116 then
                  6441+114*(s-114)
                else
                  if s<117 then
                    6670
                  else
                    6786+117*(s-117)
            else
              if s<123 then
                if s<121 then
                  7021+119*(s-119)
                else
                  7260+121*(s-121)
              else
                if s<125 then
                  7503+123*(s-123)
                else
                  if s<126 then
                    7750
                  else
                    7875+126*(s-126)
          else
            if s<137 then
              if s<132 then
                if s<130 then
                  8128+128*(s-128)
                else
                  8385+130*(s-130)
              else
                if s<134 then
                  8646+132*(s-132)
                else
                  if s<135 then
                    8911
                  else
                    9045+135*(s-135)
            else
              if s<142 then
                if s<139 then
                  9316+137*(s-137)
                else
                  if s<140 then
                    9591
                  else
                    9730+140*(s-140)
              else
                if s<144 then
                  10011+142*(s-142)
                else
                  if s<145 then
                    10296
                  else
                    10440+145*(s-145)
    else
      if s<221 then
        if s<184 then
          if s<165 then
            if s<156 then
              if s<151 then
                if s<149 then
                  10731+1*(s-147)
                else
                  10734+3*(s-149)
              else
                if s<153 then
                  10741+5*(s-151)
                else
                  if s<154 then
                    10752
                  else
                    10759+8*(s-154)
            else
              if s<160 then
                if s<158 then
                  10776+10*(s-156)
                else
                  10797+12*(s-158)
              else
                if s<162 then
                  10822+14*(s-160)
                else
                  if s<163 then
                    10851
                  else
                    10867+17*(s-163)
          else
            if s<174 then
              if s<169 then
                if s<167 then
                  10902+19*(s-165)
                else
                  10941+21*(s-167)
              else
                if s<171 then
                  10984+23*(s-169)
                else
                  if s<172 then
                    11031
                  else
                    11056+26*(s-172)
            else
              if s<179 then
                if s<176 then
                  11109+28*(s-174)
                else
                  if s<177 then
                    11166
                  else
                    11196+31*(s-177)
              else
                if s<181 then
                  11259+33*(s-179)
                else
                  if s<182 then
                    11326
                  else
                    11361+36*(s-182)
        else
          if s<202 then
            if s<193 then
              if s<188 then
                if s<186 then
                  11434+38*(s-184)
                else
                  11511+40*(s-186)
              else
                if s<190 then
                  11592+42*(s-188)
                else
                  if s<191 then
                    11677
                  else
                    11721+45*(s-191)
            else
              if s<197 then
                if s<195 then
                  11812+47*(s-193)
                else
                  11907+49*(s-195)
              else
                if s<199 then
                  12006+51*(s-197)
                else
                  if s<200 then
                    12109
                  else
                    12162+54*(s-200)
          else
            if s<211 then
              if s<206 then
                if s<204 then
                  12271+56*(s-202)
                else
                  12384+58*(s-204)
              else
                if s<208 then
                  12501+60*(s-206)
                else
                  if s<209 then
                    12622
                  else
                    12684+63*(s-209)
            else
              if s<216 then
                if s<213 then
                  12811+65*(s-211)
                else
                  if s<214 then
                    12942
                  else
                    13009+68*(s-214)
              else
                if s<218 then
                  13146+70*(s-216)
                else
                  if s<219 then
                    13287
                  else
                    13359+73*(s-219)
      else
        if s<258 then
          if s<239 then
            if s<230 then
              if s<225 then
                if s<223 then
                  13506+75*(s-221)
                else
                  13657+77*(s-223)
              else
                if s<227 then
                  13812+79*(s-225)
                else
                  if s<228 then
                    13971
                  else
                    14052+82*(s-228)
            else
              if s<234 then
                if s<232 then
                  14217+84*(s-230)
                else
                  14386+86*(s-232)
              else
                if s<236 then
                  14559+88*(s-234)
                else
                  if s<237 then
                    14736
                  else
                    14826+91*(s-237)
          else
            if s<248 then
              if s<243 then
                if s<241 then
                  15009+93*(s-239)
                else
                  15196+95*(s-241)
              else
                if s<245 then
                  15387+97*(s-243)
                else
                  if s<246 then
                    15582
                  else
                    15681+100*(s-246)
            else
              if s<253 then
                if s<250 then
                  15882+102*(s-248)
                else
                  if s<251 then
                    16087
                  else
                    16191+105*(s-251)
              else
                if s<255 then
                  16402+107*(s-253)
                else
                  if s<256 then
                    16617
                  else
                    16726+110*(s-256)
        else
          if s<276 then
            if s<267 then
              if s<262 then
                if s<260 then
                  16947+112*(s-258)
                else
                  17172+114*(s-260)
              else
                if s<264 then
                  17401+116*(s-262)
                else
                  if s<265 then
                    17634
                  else
                    17752+119*(s-265)
            else
              if s<271 then
                if s<269 then
                  17991+121*(s-267)
                else
                  18234+123*(s-269)
              else
                if s<273 then
                  18481+125*(s-271)
                else
                  if s<274 then
                    18732
                  else
                    18859+128*(s-274)
          else
            if s<285 then
              if s<280 then
                if s<278 then
                  19116+130*(s-276)
                else
                  19377+132*(s-278)
              else
                if s<282 then
                  19642+134*(s-280)
                else
                  if s<283 then
                    19911
                  else
                    20047+137*(s-283)
            else
              if s<290 then
                if s<287 then
                  20322+139*(s-285)
                else
                  if s<288 then
                    20601
                  else
                    20742+142*(s-288)
              else
                if s<292 then
                  21027+144*(s-290)
                else
                  if s<293 then
                    21316
                  else
                    21462+147*(s-293)
  else
    if s<442 then
      if s<368 then
        if s<331 then
          if s<313 then
            if s<304 then
              if s<299 then
                if s<297 then
                  21813+79*(s-295)
                else
                  21972+80*(s-297)
              else
                if s<301 then
                  22132+80*(s-299)
                else
                  22293+81*(s-301)
            else
              if s<308 then
                22536+82*(s-304)
              else
                22864+83*(s-308)
          else
            if s<322 then
              if s<317 then
                23280+84*(s-313)
              else
                if s<319 then
                  23617+85*(s-317)
                else
                  if s<320 then
                    23787
                  else
                    23872+86*(s-320)
            else
              if s<326 then
                if s<324 then
                  24044+86*(s-322)
                else
                  24216+87*(s-324)
              else
                if s<328 then
                  24390+87*(s-326)
                else
                  24564+88*(s-328)
        else
          if s<349 then
            if s<340 then
              if s<335 then
                if s<333 then
                  24828+88*(s-331)
                else
                  25005+89*(s-333)
              else
                if s<337 then
                  25183+89*(s-335)
                else
                  25362+90*(s-337)
            else
              if s<344 then
                25632+91*(s-340)
              else
                25996+92*(s-344)
          else
            if s<358 then
              if s<353 then
                26457+93*(s-349)
              else
                if s<355 then
                  26830+94*(s-353)
                else
                  if s<356 then
                    27018
                  else
                    27112+95*(s-356)
            else
              if s<363 then
                if s<360 then
                  27302+95*(s-358)
                else
                  27492+96*(s-360)
              else
                if s<365 then
                  27780+96*(s-363)
                else
                  27973+97*(s-365)
      else
        if s<405 then
          if s<386 then
            if s<377 then
              if s<372 then
                28264+98*(s-368)
              else
                28656+99*(s-372)
            else
              if s<381 then
                29152+100*(s-377)
              else
                if s<383 then
                  29553+101*(s-381)
                else
                  if s<384 then
                    29755
                  else
                    29856+102*(s-384)
          else
            if s<395 then
              if s<390 then
                if s<388 then
                  30060+102*(s-386)
                else
                  30264+103*(s-388)
              else
                if s<392 then
                  30470+103*(s-390)
                else
                  30676+104*(s-392)
            else
              if s<400 then
                if s<397 then
                  30988+104*(s-395)
                else
                  31197+105*(s-397)
              else
                31512+106*(s-400)
        else
          if s<423 then
            if s<414 then
              if s<409 then
                32043+107*(s-405)
              else
                if s<411 then
                  32472+108*(s-409)
                else
                  if s<412 then
                    32688
                  else
                    32796+109*(s-412)
            else
              if s<418 then
                if s<416 then
                  33014+109*(s-414)
                else
                  33232+110*(s-416)
              else
                if s<420 then
                  33452+110*(s-418)
                else
                  33672+111*(s-420)
          else
            if s<432 then
              if s<427 then
                if s<425 then
                  34005+111*(s-423)
                else
                  34228+112*(s-425)
              else
                if s<429 then
                  34452+112*(s-427)
                else
                  34677+113*(s-429)
            else
              if s<437 then
                35016+114*(s-432)
              else
                if s<439 then
                  35587+115*(s-437)
                else
                  if s<440 then
                    35817
                  else
                    35932+116*(s-440)
    else
      if s<516 then
        if s<479 then
          if s<460 then
            if s<451 then
              if s<446 then
                if s<444 then
                  36164+116*(s-442)
                else
                  36396+117*(s-444)
              else
                if s<448 then
                  36630+117*(s-446)
                else
                  36864+118*(s-448)
            else
              if s<455 then
                if s<453 then
                  37218+118*(s-451)
                else
                  37455+119*(s-453)
              else
                if s<457 then
                  37693+119*(s-455)
                else
                  37932+120*(s-457)
          else
            if s<469 then
              if s<464 then
                38292+121*(s-460)
              else
                38776+122*(s-464)
            else
              if s<474 then
                if s<471 then
                  39387+123*(s-469)
                else
                  if s<472 then
                    39633
                  else
                    39756+124*(s-472)
              else
                if s<476 then
                  40004+124*(s-474)
                else
                  40252+125*(s-476)
        else
          if s<497 then
            if s<488 then
              if s<483 then
                if s<481 then
                  40627+125*(s-479)
                else
                  40878+126*(s-481)
              else
                if s<485 then
                  41130+126*(s-483)
                else
                  41383+127*(s-485)
            else
              if s<492 then
                41764+128*(s-488)
              else
                42276+129*(s-492)
          else
            if s<506 then
              if s<501 then
                42922+130*(s-497)
              else
                if s<503 then
                  43443+131*(s-501)
                else
                  if s<504 then
                    43705
                  else
                    43836+132*(s-504)
            else
              if s<511 then
                if s<508 then
                  44100+132*(s-506)
                else
                  44364+133*(s-508)
              else
                if s<513 then
                  44763+133*(s-511)
                else
                  45030+134*(s-513)
      else
        if s<553 then
          if s<534 then
            if s<525 then
              if s<520 then
                45432+135*(s-516)
              else
                45972+136*(s-520)
            else
              if s<529 then
                46653+137*(s-525)
              else
                if s<531 then
                  47202+138*(s-529)
                else
                  if s<532 then
                    47478
                  else
                    47616+139*(s-532)
          else
            if s<543 then
              if s<538 then
                if s<536 then
                  47894+139*(s-534)
                else
                  48172+140*(s-536)
              else
                if s<540 then
                  48452+140*(s-538)
                else
                  48732+141*(s-540)
            else
              if s<548 then
                if s<545 then
                  49155+141*(s-543)
                else
                  49438+142*(s-545)
              else
                49864+143*(s-548)
        else
          if s<571 then
            if s<562 then
              if s<557 then
                if s<555 then
                  50581+155*(s-553)
                else
                  50891+156*(s-555)
              else
                if s<559 then
                  51203+156*(s-557)
                else
                  if s<560 then
                    51515
                  else
                    51672+156*(s-560)
            else
              if s<566 then
                if s<564 then
                  51985+157*(s-562)
                else
                  52300+158*(s-564)
              else
                if s<568 then
                  52615+159*(s-566)
                else
                  if s<569 then
                    52932
                  else
                    53091+158*(s-569)
          else
            if s<580 then
              if s<575 then
                if s<573 then
                  53408+160*(s-571)
                else
                  53727+160*(s-573)
              else
                if s<577 then
                  54047+160*(s-575)
                else
                  54367+161*(s-577)
            else
              if s<585 then
                if s<582 then
                  54850+161*(s-580)
                else
                  55173+162*(s-582)
              else
                if s<587 then
                  55659+163*(s-585)
                else
                  if s<588 then
                    55984
                  else
                    56147+164*(s-588)

private theorem slice_0 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 590 32 (row 74 values) 18=true := by decide +kernel

private theorem rows : (List.range (order 74+1)).all (row 74 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<19 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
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
  · exact slice_17
  · exact slice_18

theorem profile : Nonempty (Profile 74) :=
  profile_from_rows 74 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData74
