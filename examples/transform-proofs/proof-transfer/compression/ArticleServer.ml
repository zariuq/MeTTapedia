(* A child continues the checked OpenTheory stack, dictionary and name supply.
   Fork preserves the immutable parent for the next independent receipt. *)
let commands stack =
  let rec loop s =
    match Input.read_line () with
    | cmd -> loop (Article.process_command cmd s)
    | exception End_of_file -> s
  in loop stack

let signal s = print_endline s; flush stdout

let serve prefix output =
  Options.quiet := true;
  Options.set_output output;
  Input.set_input prefix;
  let stack = commands [] in
  close_in !Input.input_channel;
  close_out !Options.output_channel;
  signal "@ready";
  try while true do
    let input = read_line () in
    let dest = read_line () in
    flush_all ();
    match Unix.fork () with
    | 0 ->
       begin try
         Input.set_input input; Options.set_output dest;
         ignore (commands stack);
         close_out !Options.output_channel;
         flush stdout; Unix._exit 0
       with e -> prerr_endline (Printexc.to_string e); flush stderr; Unix._exit 1 end
    | pid ->
       let _,status=Unix.waitpid [] pid in
       signal (if status=Unix.WEXITED 0 then "@ok" else "@error")
  done with End_of_file -> ()
