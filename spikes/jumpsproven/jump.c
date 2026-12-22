/* A small whole program with a forward jump, for the theorem about the
   removal of jumps.

   This file is ours, not zlib's.  count_down is the toy function of
   ../transfer: a loop, and a goto out of that loop to code at the end of
   the function that writes to memory and returns, as the end of zlib's
   inflate does.  main calls it twice, once so that the jump is taken and
   once so that it is not, and then does the same with meet.

   count_down counts n down to zero, or down to `stop` if it meets that
   value first.  It stores the number of steps taken in *out and returns
   the value at which it stopped. */

unsigned count_down(unsigned n, unsigned stop, unsigned *out) {
    unsigned steps = 0;

    while (n != 0) {
        if (n == stop)
            goto leave;
        n--;
        steps++;
    }
  leave:
    *out = steps;
    return n;
}

/* The same count with nothing to store.  Here the label is on the last
   statement of the function, where in count_down a statement follows it.
   The removal treats the two differently. */

unsigned meet(unsigned n, unsigned stop) {
    while (n != 0) {
        if (n == stop)
            goto found;
        n--;
    }
  found:
    return n;
}

int main(void) {
    unsigned steps;
    unsigned at;

    at = count_down(10, 4, &steps);
    at = count_down(3, 7, &steps);
    at = meet(10, 4);
    at = meet(3, 7);
    return 0;
}
